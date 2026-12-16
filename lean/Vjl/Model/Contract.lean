/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Model.View

namespace Vjl

def irange (a b : Int) : List Int := (List.range (b - a + 1).toNat).map (fun k : Nat => a + (k : Int))

def slice {α : Type} (l : List α) (a b : Int) : List α := (l.drop (a - 1).toNat).take (b - a + 1).toNat

namespace Contract

structure Outcome (α : Type) where
  value : α
  defined : Prop
  [canDecide : Decidable defined]

attribute [instance] Outcome.canDecide

namespace Outcome

def pure (x : α) : Outcome α := ⟨x, True⟩

def checked (x : α) (p : Prop) [Decidable p] : Outcome α := ⟨x, p⟩

def bind (x : Outcome α) (f : α → Outcome β) : Outcome β :=
  let y := f x.value
  checked y.value (x.defined ∧ y.defined)

def result (x : Outcome α) : Option α := if x.defined then some x.value else none

theorem eq_of_fields {x y : Outcome α} (domains : x.defined ↔ y.defined)
    (values : x.value = y.value) : x = y := by
  obtain ⟨x, p, dp⟩ := x
  obtain ⟨y, q, dq⟩ := y
  change p ↔ q at domains
  obtain rfl := propext domains
  change x = y at values
  cases values
  congr 1 <;> apply Subsingleton.elim

def Holds (x : Outcome Bool) : Prop := x.defined ∧ x.value = true

def Refutes (x : Outcome Bool) : Prop := x.defined ∧ x.value = false

instance (x : Outcome Bool) : Decidable x.Holds := inferInstanceAs (Decidable (_ ∧ _))
instance (x : Outcome Bool) : Decidable x.Refutes := inferInstanceAs (Decidable (_ ∧ _))

def branch (condition : Outcome Bool) (yes no : Unit → Outcome α) : Outcome α :=
  let choice := if condition.Holds then yes () else no ()
  checked choice.value (condition.defined ∧ choice.defined)

def truthValue (c : Outcome Bool) : Outcome Bool := checked (decide c.Holds) c.defined

def mapList (xs : List α) (f : α → Outcome β) : Outcome (List β) :=
  checked (xs.map fun x => (f x).value) (∀ x ∈ xs, (f x).defined)

def returns (r : Outcome Bool) (b : Bool) : Prop := r.defined ∧ r.value = b

instance (r : Outcome Bool) (b : Bool) : Decidable (r.returns b) := inferInstanceAs (Decidable (_ ∧ _))

def scan (keep : Bool) (xs : List Int) (f : Int → Outcome Bool) : Outcome Bool :=
  checked (if ∀ x ∈ xs, (f x).returns keep then keep else !keep)
    (∀ x ∈ xs, (∀ y ∈ xs, y < x → (f y).returns keep) → (f x).defined)

def totalScan (keep : Bool) (xs : List Int) (f : Int → Outcome Bool) : Outcome Bool :=
  scan keep xs f

noncomputable def quantify {α : Type} (every : Bool) (domain : α → Prop) (p : α → Outcome Bool) : Outcome Bool := by
  classical
  exact .checked (if every then decide (∀ x, domain x → (p x).value = true)
                           else decide (∃ x, domain x ∧ (p x).value = true)) (∀ x, domain x → (p x).defined)

def recursive [Inhabited β] (measure : α → Nat) (body : (α → Outcome β) → α → Outcome β)
    (x : α) : Outcome β :=
  body (fun y => if _h : measure y < measure x then recursive measure body y else checked default False) x
termination_by measure x

theorem recursive_solution [Inhabited β] (measure : α → Nat) (body : (α → Outcome β) → α → Outcome β)
    (solution : α → Outcome β)
    (step : ∀ x, body (fun y => if measure y < measure x then solution y else checked default False) x = solution x)
    (x : α) : recursive measure body x = solution x := by
  rw [recursive]
  have calls : (fun y => if _h : measure y < measure x then recursive measure body y else checked default False) =
      (fun y => if measure y < measure x then solution y else checked default False) := by
    funext y
    split
    · exact recursive_solution measure body solution step y
    · rfl
  rw [calls]
  exact step x
termination_by measure x

end Outcome

inductive IntOp where
  | add | sub | mul | div | rem | fld | mod | pow | min | max

def IntOp.apply : IntOp → Int → Int → Outcome Int
  | .add, a, b => .pure (a + b)
  | .sub, a, b => .pure (a - b)
  | .mul, a, b => .pure (a * b)
  | .div, a, b => .checked (a.tdiv b) (b ≠ 0)
  | .rem, a, b => .checked (a.tmod b) (b ≠ 0)
  | .fld, a, b => .checked (a.fdiv b) (b ≠ 0)
  | .mod, a, b => .checked (a.fmod b) (b ≠ 0)
  | .pow, a, b => .checked (a ^ b.toNat) (0 ≤ b)
  | .min, a, b => .pure (Min.min a b)
  | .max, a, b => .pure (Max.max a b)

inductive Relation where
  | lt | le | gt | ge

def Relation.apply : Relation → Int → Int → Bool
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (a > b)
  | .ge, a, b => decide (a ≥ b)

inductive BoolOp where
  | and | or | xor

def BoolOp.apply : BoolOp → Bool → Bool → Bool
  | .and, a, b => a && b
  | .or, a, b => a || b
  | .xor, a, b => a != b

def bitResult (t : IntTy) (op : BitOp) (a b : Int) : Outcome Int :=
  let r := t.wrap (op.apply t a b)
  match op with
  | .shl | .lshr => .checked r (0 ≤ b ∧ IntTy.i64.InRange b)
  | .ashr => .checked r ((0 ≤ b ∧ IntTy.i64.InRange b) ∧ t.InRange a)
  | _ => .pure r

inductive FloatUnary : Type → Type where
  | neg : FloatUnary Binary64
  | abs : FloatUnary Binary64
  | sqrt : FloatUnary Binary64
  | isNaN : FloatUnary Bool
  | isFinite : FloatUnary Bool
  | decompose : FloatUnary (Int × Int × Int)

def FloatUnary.apply : FloatUnary α → Binary64 → Outcome α
  | .neg, x => .pure x.neg
  | .abs, x => .pure x.abs
  | .sqrt, x => .checked x.sqrt (x.less (.zero false) = false)
  | .isNaN, x => .pure x.isNaN
  | .isFinite, x => .pure x.isFinite
  | .decompose, x => .pure x.decompose

inductive FloatBinary : Type → Type where
  | add : FloatBinary Binary64
  | sub : FloatBinary Binary64
  | mul : FloatBinary Binary64
  | div : FloatBinary Binary64
  | eq : FloatBinary Bool
  | ne : FloatBinary Bool
  | lt : FloatBinary Bool
  | le : FloatBinary Bool
  | gt : FloatBinary Bool
  | ge : FloatBinary Bool
  | isequal : FloatBinary Bool

def FloatBinary.apply : FloatBinary α → Binary64 → Binary64 → α
  | .add, x, y => x.add y
  | .sub, x, y => x.sub y
  | .mul, x, y => x.mul y
  | .div, x, y => x.div y
  | .eq, x, y => x.eqIEEE y
  | .ne, x, y => !(x.eqIEEE y)
  | .lt, x, y => x.less y
  | .le, x, y => x.lessEqual y
  | .gt, x, y => y.less x
  | .ge, x, y => y.lessEqual x
  | .isequal, x, y => x.isequal y

inductive Expr (Var : Type → Type) : Type → Type 1 where
  | var (v : Var α) : Expr Var α
  | integer (x : Int) : Expr Var Int
  | boolean (b : Bool) : Expr Var Bool
  | float (bits : UInt64) : Expr Var Binary64
  | floatOfInt (a : Expr Var Int) : Expr Var Binary64
  | floatUnary (op : FloatUnary α) (a : Expr Var Binary64) : Expr Var α
  | floatBinary (op : FloatBinary α) (a b : Expr Var Binary64) : Expr Var α
  | string (s : Str) : Expr Var Str
  | unit : Expr Var Unit
  | intOp (op : IntOp) (a b : Expr Var Int) : Expr Var Int
  | neg (a : Expr Var Int) : Expr Var Int
  | abs (a : Expr Var Int) : Expr Var Int
  | convert (t : IntTy) (a : Expr Var Int) : Expr Var Int
  | bitBinary (t : IntTy) (op : BitOp) (a b : Expr Var Int) : Expr Var Int
  | complement (t : IntTy) (a : Expr Var Int) : Expr Var Int
  | boolOp (op : BoolOp) (a b : Expr Var Bool) : Expr Var Bool
  | relation (op : Relation) (a b : Expr Var Int) : Expr Var Bool
  | eq [DecidableEq α] (a b : Expr Var α) : Expr Var Bool
  | not (a : Expr Var Bool) : Expr Var Bool
  | truthValue (a : Expr Var Bool) : Expr Var Bool
  | andThen (a b : Expr Var Bool) : Expr Var Bool
  | orElse (a b : Expr Var Bool) : Expr Var Bool
  | cond (c : Expr Var Bool) (a b : Expr Var α) : Expr Var α
  | undefined [Inhabited α] : Expr Var α
  | letE (a : Expr Var α) (body : Var α → Expr Var β) : Expr Var β
  | pair (a : Expr Var α) (b : Expr Var β) : Expr Var (α × β)
  | fst (a : Expr Var (α × β)) : Expr Var α
  | snd (a : Expr Var (α × β)) : Expr Var β
  | nil : Expr Var (List α)
  | cons (x : Expr Var α) (xs : Expr Var (List α)) : Expr Var (List α)
  | append (xs ys : Expr Var (List α)) : Expr Var (List α)
  | range (a b : Expr Var Int) : Expr Var (List Int)
  | size (xs : Expr Var (List α)) : Expr Var Int
  | matrixSize (a : Expr Var (MatrixValue α)) (d : Expr Var Int) : Expr Var Int
  | matrixGet [Inhabited α] (a : Expr Var (MatrixValue α)) (i j : Expr Var Int) : Expr Var α
  | matrixLength (a : Expr Var (MatrixValue α)) : Expr Var Int
  | strLength (s : Expr Var Str) : Expr Var Int
  | get [Inhabited α] (xs : Expr Var (List α)) (i : Expr Var Int) : Expr Var α
  | slice (xs : Expr Var (List α)) (lo hi : Expr Var Int) : Expr Var (List α)
  | member [DecidableEq α] (x : Expr Var α) (xs : Expr Var (List α)) : Expr Var Bool
  | map (xs : Expr Var (List α)) (body : Var α → Expr Var β) : Expr Var (List β)
  | scan (keep total : Bool) (lo hi : Expr Var Int) (body : Var Int → Expr Var Bool) : Expr Var Bool
  | sum (xs : Expr Var (List Int)) : Expr Var Int
  | call (id : String) (method : α → Outcome β) (run : α → Option β) (args : Expr Var α) : Expr Var β

def Expr.denote : Expr Id α → Outcome α
  | .var v => .pure v
  | .integer x => .pure x
  | .boolean b => .pure b
  | .float bits => .pure (Binary64.ofBits bits)
  | .floatOfInt a => a.denote.bind fun x => .pure (Binary64.ofInt x)
  | .floatUnary op a => a.denote.bind op.apply
  | .floatBinary op a b => a.denote.bind fun x => b.denote.bind fun y => .pure (op.apply x y)
  | .string s => .pure s
  | .unit => .pure ()
  | .intOp op a b => a.denote.bind fun x => b.denote.bind fun y => op.apply x y
  | .neg a => a.denote.bind fun x => .pure (-x)
  | .abs a => a.denote.bind fun x => .pure (if x < 0 then -x else x)
  | .convert t a => a.denote.bind fun x => .checked x (t.InRange x)
  | .bitBinary t op a b => a.denote.bind fun x => b.denote.bind fun y => bitResult t op x y
  | .complement t a => a.denote.bind fun x => .pure (t.wrap (BitFn.apply t .not x))
  | .boolOp op a b => a.denote.bind fun x => b.denote.bind fun y => .pure (op.apply x y)
  | .relation op a b => a.denote.bind fun x => b.denote.bind fun y => .pure (op.apply x y)
  | @Expr.eq _ _ _ a b => a.denote.bind fun x => b.denote.bind fun y => .pure (decide (x = y))
  | .not a => a.denote.bind fun x => .pure (!x)
  | .truthValue a => a.denote.truthValue
  | .andThen a b => .branch a.denote (fun _ => b.denote) (fun _ => .pure false)
  | .orElse a b => .branch a.denote (fun _ => .pure true) (fun _ => b.denote)
  | .cond c a b => .branch c.denote (fun _ => a.denote) (fun _ => b.denote)
  | @Expr.undefined _ _ _ => .checked default False
  | .letE x body => x.denote.bind fun v => (body v).denote
  | .pair a b => a.denote.bind fun x => b.denote.bind fun y => .pure (x, y)
  | .fst a => a.denote.bind fun x => .pure x.1
  | .snd a => a.denote.bind fun x => .pure x.2
  | .nil => .pure []
  | .cons x xs => x.denote.bind fun v => xs.denote.bind fun vs => .pure (v :: vs)
  | .append xs ys => xs.denote.bind fun a => ys.denote.bind fun b => .pure (a ++ b)
  | .range a b => a.denote.bind fun lo => b.denote.bind fun hi => .pure (irange lo hi)
  | .size xs => xs.denote.bind fun vs => .pure (vs.length : Int)
  | .matrixSize a d => a.denote.bind fun v => d.denote.bind fun k =>
      .checked (v.dimension k) (1 ≤ k)
  | @Expr.matrixGet _ _ _ a i j => a.denote.bind fun v => i.denote.bind fun row => j.denote.bind fun col =>
      .checked (v.get row col) ((1 ≤ row ∧ row ≤ v.rows) ∧ (1 ≤ col ∧ col ≤ v.cols))
  | .matrixLength a => a.denote.bind fun v => .pure (v.rows * v.cols)
  | .strLength s => s.denote.bind fun v => .pure (strChars 0 v : Int)
  | @Expr.get _ _ _ xs i => xs.denote.bind fun vs => i.denote.bind fun k =>
      .checked vs⟦k⟧ (1 ≤ k ∧ k ≤ vs.length)
  | .slice xs a b => xs.denote.bind fun vs => a.denote.bind fun lo => b.denote.bind fun hi =>
      .checked (Vjl.slice vs lo hi) (hi < lo ∨ (1 ≤ lo ∧ hi ≤ vs.length))
  | @Expr.member _ _ _ x xs => x.denote.bind fun a => xs.denote.bind fun vs => .pure (decide (a ∈ vs))
  | .map xs f => xs.denote.bind fun vs => .mapList vs (fun v => (f v).denote)
  | .scan keep total a b f => a.denote.bind fun lo => b.denote.bind fun hi =>
      (if total then Outcome.totalScan else Outcome.scan) keep (irange lo hi) (fun i => (f i).denote)
  | .sum xs => xs.denote.bind fun vs => .pure vs.sum
  | .call _ f _ args => args.denote.bind f

abbrev present (meaning display : Prop) (_ : meaning ↔ display) : Prop := display

end Contract

end Vjl
