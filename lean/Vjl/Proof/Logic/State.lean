/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Ty

namespace Vjl.Logic

noncomputable section

inductive Kind where
  | cond | overflow | bounds | div | domain | convert | alias | modifies | fresh | unsupported | fuel
  | inv | measure | post | pre | variant | param | alloc | frame
  deriving DecidableEq, Repr

@[reducible] def Obl (_k : Kind) (_l : String) (p : Prop) : Prop := p

@[reducible] def Seg (_l : String) (p : Prop) : Prop := p

@[reducible] def Hyp (_n : String) (p : Prop) : Prop := p

@[reducible] def Ret {α : Sort u} (_r : α) (p : Prop) : Prop := p

def getD {α : Type u} (xs : List α) (i : Nat) (d : α) : α := xs.getD i d

def get? {α : Type u} (xs : List α) (i : Nat) : Option α := xs[i]?

def setAt {α : Type u} (xs : List α) (i : Nat) (y : α) : List α := xs.set i y

def snoc {α : Type u} (xs : List α) (y : α) : List α := xs ++ [y]

def drop {α : Type u} (n : Nat) (xs : List α) : List α := xs.drop n

def len {α : Type u} (xs : List α) : Nat := xs.length

def map {α : Type u} {β : Type v} (f : α → β) (xs : List α) : List β := xs.map f

def memN (n : Nat) (xs : List Nat) : Bool := xs.contains n

def beqNs : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && beqNs as bs
  | _, _ => false

def allIn (ms : List Nat) : List Nat → Bool
  | [] => true
  | k :: ks => memN k ms && allIn ms ks

def lookup {α : Type u} (i : Nat) (bindings : List (Nat × α)) : Option α := bindings.lookup i

def castT {α β : Type} (h : α = β) (a : α) : β := @Eq.rec Type α (fun γ _ => γ) a β h

inductive SVal : Type 1 where
  | int (t : IntTy) (x : Int)
  | big (x : Int)
  | lit (b : Bool)
  | prop (k : Kind) (p : Prop)
  | nothing
  | sym (tag : Nat)
  | tuple (vs : List SVal)
  | struct (tag : Nat) (vs : List SVal)
  | obj (k : Nat)
  | raw (v : Value)
  | val (t : Ty) (x : t.M)

def SVal.ofValue (v : Value) : SVal :=
  @Value.rec (fun _ => SVal) (fun _ => List SVal) .nothing (fun b => .lit b) (fun t x => .int t x)
    (fun x => .big x) (fun f => .raw (.float f)) (fun s => .raw (.str s)) (fun _ ih => .tuple ih)
    (fun g _ ih => .struct g ih) (fun r => .raw (.ref r)) (fun g => .sym g) [] (fun _ _ ih ihs => ih :: ihs) v

def SVal.ofValues (vs : List Value) : List SVal :=
  @Value.rec_1 (fun _ => SVal) (fun _ => List SVal) .nothing (fun b => .lit b) (fun t x => .int t x)
    (fun x => .big x) (fun f => .raw (.float f)) (fun s => .raw (.str s)) (fun _ ih => .tuple ih)
    (fun g _ ih => .struct g ih) (fun r => .raw (.ref r)) (fun g => .sym g) [] (fun _ _ ih ihs => ih :: ihs) vs

mutual
def Ty.sval : (t : Ty) → t.M → SVal
  | .int t, x => .int t x
  | .big, x => .big x
  | .bool, b => .prop .cond (b = true)
  | .nothing, _ => .nothing
  | .sym g, _ => .sym g
  | .tuple fs, x => .tuple (Ty.svals fs x)
  | .struct g fs, x => .struct g (Ty.svals fs x)
  | .float, x => .raw (.float x)
  | .str, x => .raw (.str x)
  | .tagged _ t, x => Ty.sval t x
  | .raw, x => .raw x
  | .vec e, x => .val (.vec e) x
  | .vecvec e, x => .val (.vecvec e) x
  | .list e, xs => .val (.list e) xs
  | .mstruct g fs, x => .val (.mstruct g fs) x

def Ty.svals : (ts : List Ty) → Ty.Ms ts → List SVal
  | [], _ => []
  | t :: ts, (x, xs) => Ty.sval t x :: Ty.svals ts xs
end

def Ty.isPure : Ty → Bool
  | .vec _ | .vecvec _ | .mstruct _ _ => false
  | _ => true

def Ty.solid : Ty → Bool
  | .tagged _ t => t.solid
  | .raw => false
  | .sym g => !(Nat.beq g 0)
  | _ => true

theorem Ty.enc_solid : ∀ (e : Ty) (x : e.M), e.solid = true → Ty.enc e x ≠ .sym 0 := by
  intro e
  induction e using Ty.rec (motive_2 := fun _ => True) with
  | tagged _ _ _ ih => exact ih
  | sym tag => intro x hs h; simp only [Ty.enc, Value.sym.injEq] at h; subst tag; cases hs
  | _ => first | trivial | (intros; simp_all [Ty.solid, Ty.enc])

def Ty.encSafe : Ty → Bool
  | .tagged _ t => t.encSafe
  | .raw => false
  | _ => true

inductive Stamp where
  | entry
  | fresh
  | alloc (born : Nat)
  | other

inductive SObj where
  | none
  | vec (e : Ty) (ref : Nat) (xs : List e.M) (stamp : Stamp) (epoch : Nat)
  | vecvec (e : Ty) (ref : Nat) (refs : List Nat) (xss : List (List e.M)) (stamp : Stamp)
      (epoch : Nat)
  | cell (tag : Nat) (ref : Nat) (fs : List SVal) (stamp : Stamp) (epoch : Nat)

namespace SObj

def ref : SObj → Nat
  | .none => 0
  | .vec _ r _ _ _ => r
  | .vecvec _ r _ _ _ _ => r
  | .cell _ r _ _ _ => r

def stamp : SObj → Stamp
  | .none => .other
  | .vec _ _ _ s _ => s
  | .vecvec _ _ _ _ s _ => s
  | .cell _ _ _ s _ => s

def epoch : SObj → Nat
  | .none => 0
  | .vec _ _ _ _ n => n
  | .vecvec _ _ _ _ _ n => n
  | .cell _ _ _ _ n => n

def reach : SObj → List Nat
  | .none => []
  | .vec _ r _ _ _ => [r]
  | .vecvec _ r refs _ _ _ => r :: refs
  | .cell _ r _ _ _ => [r]

def isVec : SObj → Bool
  | .vec .. => true
  | .cell .. => true
  | _ => false

def vecAs (e : Ty) : SObj → Option (List e.M)
  | .vec e' _ xs _ _ => match h : Ty.beq e' e with
    | true => some (castT (congrArg (fun t => List (Ty.M t)) (Ty.eq_of_beq e' e h)) xs)
    | false => Option.none
  | _ => Option.none

def vecvecAs (e : Ty) : SObj → Option (List (List e.M))
  | .vecvec e' _ _ xss _ _ => match h : Ty.beq e' e with
    | true => some (castT (congrArg (fun t => List (List (Ty.M t))) (Ty.eq_of_beq e' e h)) xss)
    | false => Option.none
  | _ => Option.none

def apart (o : SObj) (ρ : Nat) : Prop :=
  match o with
  | .none => True
  | .vec _ r _ _ _ => ρ ≠ r
  | .vecvec _ r refs _ _ _ => ρ ≠ r ∧ ρ ∉ refs
  | .cell _ r _ _ _ => ρ ≠ r

def apartS (oj ok : SObj) : Prop :=
  match oj, ok with
  | .vec e _ xs _ _, .vecvec _ _ _ xss _ _ => match Ty.encSafe e with
    | true => xs ≠ [] ∨ xss ≠ [] ∨ ok.ref ≠ oj.ref
    | false => ok.ref ≠ oj.ref
  | .vecvec _ r' refs' xss' _ _, .vec e r xs _ _ => match Ty.encSafe e with
    | true => (xss' ≠ [] ∨ xs ≠ [] ∨ r ≠ r') ∧ r ∉ refs'
    | false => r ≠ r' ∧ r ∉ refs'
  | .cell .., .vec .. | .cell .., .vecvec .. | .vec .., .cell .. | .vecvec .., .cell .. => True
  | oj, ok => oj.apart ok.ref

end SObj

def Stamp.isNew : Stamp → Bool
  | .fresh | .alloc _ => true
  | _ => false

def Stamp.isEntry : Stamp → Bool
  | .entry => true
  | _ => false

def Stamp.bornAfter (e : Nat) : Stamp → Bool
  | .alloc b => Nat.blt e b
  | _ => false

inductive HeapType where
  | vector (element : Ty)
  | cell (tag : Nat)

def HeapType.ofObj : Obj → HeapType
  | .vec _ e => .vector e
  | .mut g _ => .cell g

def HeapType.beq : HeapType → HeapType → Bool
  | .vector a, .vector b => Ty.beq a b
  | .cell a, .cell b => Nat.beq a b
  | _, _ => false

def SObj.headType : SObj → Option HeapType
  | .none => Option.none
  | .vec e .. => some (.vector e)
  | .vecvec e .. => some (.vector (.vectorRef e))
  | .cell g .. => some (.cell g)

def SObj.reachTypes : SObj → List HeapType
  | .none => []
  | .vec e .. => [.vector e]
  | .vecvec e .. => [.vector (.vectorRef e), .vector e]
  | .cell g .. => [.cell g]

def differentHeads (x y : SObj) : Bool :=
  match x.headType, y.headType with
  | some a, some b => !(HeapType.beq a b)
  | _, _ => false

def differ (oj ok : SObj) : Bool :=
  match ok.headType with
  | none => false
  | some t => !(oj.reachTypes.any (HeapType.beq t))

def distinct (oj ok : SObj) : Bool :=
  match oj, ok with
  | .none, _ => true
  | _, .none => true
  | oj, ok =>
    (oj.stamp.isEntry && ok.stamp.isNew) || ok.stamp.bornAfter oj.epoch ||
      (oj.isVec && ((ok.stamp.isEntry && oj.stamp.isNew) || oj.stamp.bornAfter ok.epoch)) ||
      differ oj ok

def SVal.toInt? : SVal → Option Int
  | .int _ x => some x
  | .big x => some x
  | _ => none

def castVal (t' t : Ty) (x : t'.M) : Option t.M :=
  match h : Ty.beq t' t with
  | true => some (castT (congrArg Ty.M (Ty.eq_of_beq t' t h)) x)
  | false => none

mutual
def SVal.closed : SVal → Option Value
  | .nothing => some .nothing
  | .lit b => some (.bool b)
  | .int t x => some (.int t x)
  | .big x => some (.big x)
  | .sym g => some (.sym g)
  | .raw v => some v
  | .tuple vs => match SVal.closeds vs with
    | some ws => some (.tuple ws)
    | none => none
  | .struct g vs => match SVal.closeds vs with
    | some ws => some (.struct g ws)
    | none => none
  | _ => none

def SVal.closeds : List SVal → Option (List Value)
  | [] => some []
  | v :: vs => match SVal.closed v, SVal.closeds vs with
    | some w, some ws => some (w :: ws)
    | _, _ => none
end

mutual
def Ty.ofSValP : (t : Ty) → SVal → Option t.M
  | .tagged _ t, v => Ty.ofSValP t v
  | t, .val t' x => castVal t' t x
  | .int t, .int t' x => match IntTy.beqL t' t with
    | true => some x
    | false => none
  | .big, .big x => some x
  | .bool, .lit b => some b
  | .bool, .prop _ p => some (@decide p (Classical.propDecidable p))
  | .nothing, .nothing => some ()
  | .sym g, .sym g' => match Nat.beq g g' with
    | true => some ()
    | false => none
  | .tuple fs, .tuple vs => Ty.ofSValsP fs vs
  | .struct g fs, .struct g' vs => match Nat.beq g g' with
    | true => Ty.ofSValsP fs vs
    | false => none
  | .raw, v => SVal.closed v
  | .float, .raw (.float f) => some f
  | .str, .raw (.str s) => some s
  | _, _ => none

def Ty.ofSValsP : (ts : List Ty) → List SVal → Option (Ty.Ms ts)
  | [], [] => some ()
  | t :: ts, v :: vs => match Ty.ofSValP t v, Ty.ofSValsP ts vs with
    | some x, some xs => some (x, xs)
    | _, _ => none
  | _, _ => none
end

def SObj.cellAs (g : Nat) (fs : List Ty) : SObj → Option (Ty.Ms fs)
  | .cell tag _ vs _ _ => match Nat.beq g tag with
    | true => Ty.ofSValsP fs vs
    | false => Option.none
  | _ => Option.none

def Ty.ofObj : (t : Ty) → SObj → Option t.M
  | .vec e, o => o.vecAs e
  | .vecvec e, o => o.vecvecAs e
  | .int _, _ | .big, _ | .bool, _ | .float, _ | .str, _ | .nothing, _ | .sym _, _ | .raw, _ | .tagged _ _, _
  | .tuple _, _ | .struct _ _, _ | .list _, _ => none
  | .mstruct g fs, o => o.cellAs g fs

def Ty.ofSVal (objs : List SObj) : (t : Ty) → SVal → Option t.M
  | .vec e, .obj k => (getD objs k .none).vecAs e
  | .vecvec e, .obj k => (getD objs k .none).vecvecAs e
  | .mstruct g fs, .obj k => (getD objs k .none).cellAs g fs
  | t, .val t' x => match Ty.isPure t with
    | true => castVal t' t x
    | false => none
  | t, v => Ty.ofSValP t v

def Ty.ofSVals (objs : List SObj) : (ts : List Ty) → List SVal → Option (Ty.Ms ts)
  | [], [] => some ()
  | t :: ts, v :: vs => match Ty.ofSVal objs t v, Ty.ofSVals objs ts vs with
    | some x, some xs => some (x, xs)
    | _, _ => none
  | _, _ => none

abbrev Registers := List (Nat × SVal)

def Registers.read (regs : Registers) (i : Nat) : Option SVal := lookup i regs

def Registers.write (regs : Registers) (i : Nat) (v : SVal) : Registers := (i, v) :: regs

def Registers.restrict (keep : List Bool) : Registers → Registers
  | [] => []
  | (i, v) :: rest => match getD keep i false with
    | true => (i, v) :: Registers.restrict keep rest
    | false => Registers.restrict keep rest

structure St : Type 1 where
  regs : Registers
  objs : List SObj
  wrote : List Nat
  time : Nat

def indexed {α : Type u} : Nat → List α → List (Nat × α)
  | _, [] => []
  | i, x :: xs => (i, x) :: indexed (i + 1) xs

namespace St

def arg (st : St) : Arg → Option SVal
  | .var i => st.regs.read i
  | .const v => some (SVal.ofValue v)

def args (st : St) : List Arg → Option (List SVal)
  | [] => some []
  | a :: as => match st.arg a, st.args as with
    | some v, some vs => some (v :: vs)
    | _, _ => none

def set (st : St) (d : Nat) (v : SVal) : St := ⟨st.regs.write d v, st.objs, st.wrote, st.time⟩

abbrev obj (st : St) (k : Nat) : SObj := getD st.objs k .none

def write (st : St) (k : Nat) (o : SObj) : St :=
  ⟨st.regs, setAt st.objs k o,
    match (st.obj k).stamp.isNew with
    | true => st.wrote
    | false => k :: st.wrote,
    st.time⟩

def push (st : St) (o : SObj) : St := ⟨st.regs, snoc st.objs o, st.wrote, st.time + 1⟩

def restrict (keep : List Bool) (st : St) : St := ⟨st.regs.restrict keep, st.objs, st.wrote, st.time⟩

def enter (st : St) (vs : List SVal) : St := ⟨indexed 0 vs, st.objs, st.wrote, st.time⟩

def leave (callee caller : St) : St := ⟨caller.regs, callee.objs, callee.wrote, callee.time⟩

end St

mutual
inductive SVal.Enc (objs : List SObj) : SVal → Value → Prop
  | int {t x} : t.InRange x → SVal.Enc objs (.int t x) (.int t x)
  | big {x} : SVal.Enc objs (.big x) (.big x)
  | lit {b} : SVal.Enc objs (.lit b) (.bool b)
  | prop {k p b} : (b = true ↔ p) → SVal.Enc objs (.prop k p) (.bool b)
  | nothing : SVal.Enc objs .nothing .nothing
  | sym {g} : SVal.Enc objs (.sym g) (.sym g)
  | tuple {vs ws} : SVal.Encs objs vs ws → SVal.Enc objs (.tuple vs) (.tuple ws)
  | struct {g vs ws} : SVal.Encs objs vs ws → SVal.Enc objs (.struct g vs) (.struct g ws)
  | obj {k o} : objs[k]? = some o → o.isVec ∨ (∃ e r refs xss s n, o = .vecvec e r refs xss s n) →
      SVal.Enc objs (.obj k) (.ref o.ref)
  | raw {v} : SVal.Enc objs (.raw v) v
  | val {t x} : Ty.ok t x → SVal.Enc objs (.val t x) (Ty.enc t x)

inductive SVal.Encs (objs : List SObj) : List SVal → List Value → Prop
  | nil : SVal.Encs objs [] []
  | cons {v vs w ws} : SVal.Enc objs v w → SVal.Encs objs vs ws → SVal.Encs objs (v :: vs) (w :: ws)
end

namespace SObj

def Holds (h : Heap) : SObj → Prop
  | .none => True
  | .vec e r xs _ _ => IsVec h r (Ty.enc e) (Ty.ok e) xs e
  | .vecvec e r refs xss _ _ => IsVecVec h r refs (Ty.enc e) (Ty.ok e) xss e
  | .cell tag r fs _ _ => ∃ ws, h[r]? = some (.mut tag ws) ∧ SVal.Encs [] fs ws

def StampOk (h₀ : Heap) (o : SObj) : Prop :=
  match o.stamp with
  | .entry => ∀ r ∈ o.reach, r < h₀.length
  | .fresh | .alloc _ => h₀.length ≤ o.ref
  | .other => True

end SObj

structure RCtx where
  h₀ : Heap
  nvars : Nat
  args : List Value
  init : List SObj
  np : Nat

def Registers.Enc (regs : Registers) (objs : List SObj) (env : Env) : Prop :=
  ∀ i v, regs.read i = some v → ∃ w, env.get i = some w ∧ SVal.Enc objs v w

structure HeapRep (entry heap : Heap) (initial objs : List SObj) (params time : Nat)
    (wrote : List Nat) : Prop where
  objects : ∀ o ∈ objs, o.Holds heap ∧ o.StampOk entry ∧ o.epoch < time ∧
    ∀ b, o.stamp = .alloc b → b = o.epoch
  freshApart : ∀ (j k : Nat) (oj ok : SObj), objs[j]? = some oj → objs[k]? = some ok → ∀ b, ok.stamp = .alloc b →
    oj.epoch < b → ok.ref ∉ oj.reach
  heapSize : entry.length ≤ heap.length
  frame : Frame entry heap (wrote.map fun k => (getD objs k .none).ref)
  writtenLive : ∀ k ∈ wrote, ∃ o, objs[k]? = some o ∧ o ≠ .none
  paramRef : ∀ i, i < params → (getD objs i .none).ref = (getD initial i .none).ref
  unmodified : ∀ i, i < params → i ∉ wrote → objs[i]? = initial[i]?
  objectCount : initial.length ≤ objs.length

abbrev St.HeapRep (c : RCtx) (st : St) (h : Heap) : Prop :=
  Vjl.Logic.HeapRep c.h₀ h c.init st.objs c.np st.time st.wrote

structure St.Rep (c : RCtx) (st : St) (env : Env) (h : Heap) : Prop where
  registerCount : c.nvars ≤ env.length
  registers : st.regs.Enc st.objs env
  storage : St.HeapRep c st h

end

end Vjl.Logic
