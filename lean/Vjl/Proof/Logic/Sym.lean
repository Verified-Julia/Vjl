/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Spec
import Vjl.Proof.IntDict

namespace Vjl.Logic

noncomputable section

inductive Out : Type 1 where
  | ok (v : SVal) (st : St)
  | obl (k : Kind) (l : String) (p : Prop) (o : Out)
  | hyp (p : Prop) (o : Out)
  | both (a b : Out)
  | all (n : String) (t : Ty) (o : t.M → Out)
  | ref (n : String) (o : Nat → Out)
  | refs (n : String) (o : List Nat → Out)
  | stuck
  | fail (l : String)

def Out.run (o : Out) (K : SVal → St → Prop) : Prop :=
  Out.rec (motive := fun _ => Prop) (fun v st => K v st) (fun k l p _ r => Obl k l p ∧ r)
    (fun p _ r => p → r) (fun _ _ ra rb => ra ∧ rb) (fun n t _ r => ∀ x : Named n t.M, r x)
    (fun n _ r => ∀ x : Named n Nat, r x) (fun n _ r => ∀ x : Named n (List Nat), r x)
    (Obl .unsupported "" False) (fun l => Obl .unsupported l False) o

def Out.lab (l : String) (o : Out) : Out :=
  Out.rec (motive := fun _ => Out) (fun v st => .ok v st) (fun k l' p _ r => .obl k (l' ++ l) p r)
    (fun p _ r => .hyp p r) (fun _ _ ra rb => .both ra rb) (fun n t _ r => .all n t r)
    (fun n _ r => .ref n r) (fun n _ r => .refs n r) (.fail l) (fun l' => .fail (l' ++ l)) o

def bnot : Bool → Bool
  | true => false
  | false => true

def band : Bool → Bool → Bool
  | true, b => b
  | false, _ => false

def bor : Bool → Bool → Bool
  | true, _ => true
  | false, b => b

def beqB : Bool → Bool → Bool
  | true, b => b
  | false, b => bnot b

def aliasOut (ok : SObj) (k : Nat) : Nat → List SObj → Out → Out
  | _, [], o => o
  | j, oj :: rest, o => match Nat.beq j k, distinct oj ok with
    | false, false => .obl .alias "" (oj.apartS ok) (aliasOut ok k (j + 1) rest o)
    | _, _ => aliasOut ok k (j + 1) rest o

def aliasMany (objs : List SObj) (ks : List Nat) : Nat → List SObj → Out → Out
  | _, [], o => o
  | j, oj :: rest, o => match memN j ks with
    | true => aliasMany objs ks (j + 1) rest o
    | false => aliasOne oj ks (aliasMany objs ks (j + 1) rest o)
where
  aliasOne (oj : SObj) : List Nat → Out → Out
    | [], o => o
    | k :: ks, o => match distinct oj (getD objs k .none) with
      | true => aliasOne oj ks o
      | false => .obl .alias "" (oj.apartS (getD objs k .none)) (aliasOne oj ks o)

def okI (t : IntTy) (k : Kind) (x : Int) (st : St) : Out := .obl k "" (t.InRange x) (.ok (.int t x) st)

def sameTy (t : IntTy) : List SVal → Bool
  | [] => true
  | .int s _ :: vs => band (IntTy.beqL s t) (sameTy t vs)
  | _ :: _ => false

def withIntPair (t : IntTy) (vs : List SVal) (step : Int → Int → Out) : Out :=
  match sameTy t vs, vs with
  | true, [.int _ a, .int _ b] => step a b
  | _, _ => .stuck

def symArith (t : IntTy) (op : Int → Int → Int) (vs : List SVal) (st : St) : Out :=
  withIntPair t vs fun a b => match t.signed with
    | true => okI t .overflow (op a b) st
    | false => .ok (.int t (t.wrap (op a b))) st

def symExact (t : IntTy) (op : Int → Int → Int) (vs : List SVal) (st : St) : Out :=
  withIntPair t vs fun a b => .ok (.int t (op a b)) st

def symDivLike (t : IntTy) (op : Int → Int → Int) (vs : List SVal) (st : St) : Out :=
  withIntPair t vs fun a b => .obl .div "" (b ≠ 0 ∧ t.InRange (op a b)) (.ok (.int t (op a b)) st)

def symRemLike (t : IntTy) (op : Int → Int → Int) (vs : List SVal) (st : St) : Out :=
  withIntPair t vs fun a b => .obl .div "" (b ≠ 0) (.ok (.int t (op a b)) st)

def symCmp (rel : Int → Int → Prop) : List SVal → St → Out
  | [a, b], st => match a.toInt?, b.toInt? with
    | some x, some y => .ok (.prop .cond (rel x y)) st
    | _, _ => .stuck
  | _, _ => .stuck

def bigArgs : List SVal → Option (Int × Int)
  | [.int _ a, .big b] => some (a, b)
  | [.big a, .int _ b] => some (a, b)
  | [.big a, .big b] => some (a, b)
  | _ => none

def symBig (op : Int → Int → Int) (vs : List SVal) (st : St) : Out :=
  match bigArgs vs with
  | some (a, b) => .ok (.big (op a b)) st
  | none => .stuck

def symBigDiv (op : Int → Int → Int) (vs : List SVal) (st : St) : Out :=
  match bigArgs vs with
  | some (a, b) => .obl .div "" (b ≠ 0) (.ok (.big (op a b)) st)
  | none => .stuck

def egalS (st : St) : SVal → SVal → Option SVal
  | .nothing, .nothing => some (.lit true)
  | .int s a, .int t b => some (match IntTy.beqL s t with
    | true => .prop .cond (a = b)
    | false => .lit false)
  | .lit a, .lit b => some (.lit (beqB a b))
  | .sym a, .sym b => some (.lit (Nat.beq a b))
  | .obj j, .obj k => some (if differentHeads (st.obj j) (st.obj k) then .lit false
      else .prop .cond ((st.obj j).ref = (st.obj k).ref))
  | .nothing, .int _ _ | .nothing, .lit _ | .nothing, .prop _ _ | .nothing, .sym _
  | .nothing, .tuple _ | .nothing, .struct _ _ | .nothing, .obj _ => some (.lit false)
  | .int _ _, .nothing | .lit _, .nothing | .prop _ _, .nothing | .sym _, .nothing
  | .tuple _, .nothing | .struct _ _, .nothing | .obj _, .nothing => some (.lit false)
  | _, _ => none

def innerStamp : Stamp → Stamp
  | .entry => .entry
  | _ => .other

def symVecRead (read : Nat → Int → SVal → St → Out) : List SVal → St → Out
  | [.obj k, .int _ i], st => match st.obj k with
    | .vec e _ xs _ _ => match Ty.solid e with
      | true =>
        read xs.length i (Ty.sval e (@idx _ (Ty.inh e) xs i)) st
      | false => .stuck
    | .vecvec e _ refs xss s n =>
      read xss.length i (.obj (len st.objs)) (st.push (.vec e (refs⟦i⟧) (@idx _ instInhabitedList xss i)
        (innerStamp s) n))
    | .none | .cell .. => .stuck
  | _, _ => .stuck

def symVecGet := symVecRead fun n i v st => .obl .bounds "" (1 ≤ i ∧ i ≤ (n : Int)) (.ok v st)

def iterResult (st : St) (n : Nat) (i : Int) (value : SVal) (next : St) : Out :=
  let inside := 1 ≤ i ∧ i ≤ (n : Int)
  .both (.hyp inside (.obl .overflow "" (IntTy.i64.InRange (i + 1))
    (.ok (.tuple [value, .int .i64 (i + 1)]) next))) (.hyp (¬inside) (.ok .nothing st))

def symVecIter (vs : List SVal) (st : St) := symVecRead (iterResult st) vs st

def reStamp : Stamp → Stamp
  | .fresh | .alloc _ => .fresh
  | _ => .other

def innerOf (e : Ty) (st : St) : SVal → Option (Nat × List e.M)
  | .obj j => ((st.obj j).vecAs e).map fun ys => ((st.obj j).ref, ys)
  | _ => none

def symVVSet (st : St) (k : Nat) (e : Ty) (r : Nat) (refs : List Nat) (xss : List (List e.M)) (s : Stamp)
    (v : SVal) (i : Int) : Out :=
  match innerOf e st v with
  | some (q, ys) => .obl .bounds "" (1 ≤ i ∧ i ≤ (xss.length : Int))
      (aliasOut (st.obj k) k 0 st.objs
        (.ok (.obj k) (st.write k (.vecvec e r refs⟦i ↦ q⟧ xss⟦i ↦ ys⟧
          (reStamp s) (st.time - 1)))))
  | none => .stuck

def symVVPush (maxLength : Int) (st : St) (k : Nat) (e : Ty) (r : Nat) (refs : List Nat) (xss : List (List e.M)) (s : Stamp)
    (v : SVal) : Out :=
  match innerOf e st v with
  | some (q, ys) => .obl .overflow "" ((xss.length : Int) < min maxLength IntTy.i64.max)
      (aliasOut (st.obj k) k 0 st.objs
        (.ok (.obj k) (st.write k (.vecvec e r (refs ++ [q]) (xss ++ [ys]) (reStamp s) (st.time - 1)))))
  | none => .stuck

def symVecSet : List SVal → St → Out
  | [.obj k, v, .int _ i], st => match st.obj k with
    | .vec e r xs s n => match Ty.ofSValP e v with
      | some x => .obl .bounds "" (1 ≤ i ∧ i ≤ (xs.length : Int))
          (aliasOut (st.obj k) k 0 st.objs
            (.ok (.obj k) (st.write k (.vec e r xs⟦i ↦ x⟧ s n))))
      | none => .stuck
    | .vecvec e r refs xss s _ => symVVSet st k e r refs xss s v i
    | .none | .cell .. => .stuck
  | _, _ => .stuck

def symVecPush (maxLength : Int) : List SVal → St → Out
  | [.obj k, v], st => match st.obj k with
    | .vec e r xs s n => match Ty.ofSValP e v with
      | some x => .obl .overflow "" ((xs.length : Int) < min maxLength IntTy.i64.max)
          (aliasOut (st.obj k) k 0 st.objs (.ok (.obj k) (st.write k (.vec e r (xs ++ [x]) s n))))
      | none => .stuck
    | .vecvec e r refs xss s _ => symVVPush maxLength st k e r refs xss s v
    | .none | .cell .. => .stuck
  | _, _ => .stuck

def vectorRowsOf (e : Ty) (st : St) : SVal → Option (Nat × List Nat × List (List e.M))
  | .obj j => ((st.obj j).vecvecAs e).map fun ys => ((st.obj j).ref, (st.obj j).reach.tail, ys)
  | _ => none

def symVecAppend (maxLength maxDelta : Int) : List SVal → St → Out
  | [.obj k, source], st => match st.obj k with
    | .vec e r xs s n => match innerOf e st source with
      | some (_, ys) => .obl .overflow "" (Prim.appendFits maxLength maxDelta xs.length ys.length)
          (aliasOut (st.obj k) k 0 st.objs (.ok (.obj k) (st.write k (.vec e r (xs ++ ys) s n))))
      | none => .stuck
    | .vecvec e r refs xs s _ => match vectorRowsOf e st source with
      | some (_, qs, ys) => .obl .overflow "" (Prim.appendFits maxLength maxDelta xs.length ys.length)
          (aliasOut (st.obj k) k 0 st.objs
            (.ok (.obj k) (st.write k (.vecvec e r (refs ++ qs) (xs ++ ys) (reStamp s) (st.time-1)))))
      | none => .stuck
    | .none | .cell .. => .stuck
  | _, _ => .stuck

def symVecConcat : List SVal → St → Out
  | [.obj k, source], st => match st.obj k with
    | .vec e _ xs _ _ => match innerOf e st source with
      | some (_, ys) => .obl .overflow "" (IntTy.i64.InRange ((xs.length + ys.length : Nat) : Int))
          (.ref "concat_ref" fun r => .ok (.obj (len st.objs)) (st.push (.vec e r (xs ++ ys) (.alloc st.time) st.time)))
      | none => .stuck
    | .vecvec e _ refs xs _ _ => match vectorRowsOf e st source with
      | some (_, qs, ys) => .obl .overflow "" (IntTy.i64.InRange ((xs.length + ys.length : Nat) : Int))
          (.ref "concat_ref" fun r => .ok (.obj (len st.objs)) (st.push (.vecvec e r (refs ++ qs) (xs ++ ys) (.alloc st.time) st.time)))
      | none => .stuck
    | .none | .cell .. => .stuck
  | _, _ => .stuck

def symVecCopy : List SVal → St → Out
  | [.obj k], st => match st.obj k with
    | .vec e _ xs _ _ => .ref "copy_ref" fun ρ =>
      .ok (.obj (len st.objs)) (st.push (.vec e ρ xs (.alloc st.time) st.time))
    | .vecvec e _ refs xss _ _ => .ref "copy_ref" fun ρ =>
      .ok (.obj (len st.objs)) (st.push (.vecvec e ρ refs xss (.alloc st.time) st.time))
    | .none | .cell .. => .stuck
  | _, _ => .stuck

def symVecSort (t : IntTy) : List SVal → St → Out
  | [.obj k], st => match st.obj k with
    | .vec (.int u) r xs s n =>
      if u = t then aliasOut (st.obj k) k 0 st.objs
        (.ok (.obj k) (st.write k (.vec (.int u) r xs.mergeSort s n)))
      else .stuck
    | _ => .stuck
  | _, _ => .stuck

def symVecSlice : List SVal → St → Out
  | [.obj k, .struct _ [.int _ a, .int _ b]], st => match st.obj k with
    | .vec e _ xs _ _ => .obl .bounds "" (Prim.sliceInBounds a b xs.length) (.ref "slice_ref" fun ρ =>
        .ok (.obj (len st.objs)) (st.push (.vec e ρ (slice xs a b) (.alloc st.time) st.time)))
    | .vecvec e _ refs xss _ _ => .obl .bounds "" (Prim.sliceInBounds a b xss.length) (.ref "slice_ref" fun ρ =>
        .ok (.obj (len st.objs)) (st.push (.vecvec e ρ (slice refs a b) (slice xss a b) (.alloc st.time) st.time)))
    | .none | .cell .. => .stuck
  | _, _ => .stuck

def vecValues (e : Ty) : List SVal → Option (List e.M)
  | [] => some []
  | v :: vs => match Ty.ofSValP e v, vecValues e vs with
    | some x, some xs => some (x :: xs)
    | _, _ => none

def symVecOf (e : Ty) (vs : List SVal) (st : St) : Out :=
  match vecValues e vs with
  | some xs => .obl .overflow "" (IntTy.i64.InRange (len xs : Int)) (.ref "vec_ref" fun ρ =>
      .ok (.obj (len st.objs)) (st.push (.vec e ρ xs (.alloc st.time) st.time)))
  | none => .stuck

def symVecFill (e : Ty) : List SVal → St → Out
  | [v, .int .i64 n], st => match Ty.ofSValP e v with
    | some x => .obl .alloc "" (0 ≤ n) (.ref "fill_ref" fun ρ =>
        .ok (.obj (len st.objs)) (st.push (.vec e ρ (List.replicate n.toNat x) (.alloc st.time) st.time)))
    | none => .stuck
  | _, _ => .stuck

mutual
def _root_.Vjl.Junk.total : Junk → Bool
  | .bool => false
  | .tuple ks => Junk.totals ks
  | .struct _ ks => Junk.totals ks
  | .offset _ k => k.total
  | .element _ k => k.total
  | .int _ | .float => true

def _root_.Vjl.Junk.totals : List Junk → Bool
  | [] => true
  | k :: ks => band k.total (Junk.totals ks)
end

def _root_.Vjl.Junk.valueTotal : Junk → Bool
  | .bool => true
  | k => k.total

def symVecJunk (k : Junk) : List SVal → St → Out
  | [.int .i64 n], st => match k.valueTotal with
    | true => .obl .alloc "" (0 ≤ n) (.all "junk" (.list k.ty) fun xs =>
        .hyp (xs.length = n.toNat ∧ ∀ x ∈ xs, Ty.ok k.ty x) (.ref "undef_ref" fun ρ =>
          .ok (.obj (len st.objs)) (st.push (.vec k.ty ρ xs (.alloc st.time) st.time))))
    | false => .stuck
  | _, _ => .stuck

def symVecPop : List SVal → St → Out
  | [.obj k], st => match st.obj k with
    | .vec e r xs s n => match Ty.solid e with
      | true => .obl .bounds "" (xs ≠ [])
        (aliasOut (st.obj k) k 0 st.objs
          (.ok (Ty.sval e (@idx _ (Ty.inh e) xs xs.length)) (st.write k (.vec e r xs.dropLast s n))))
      | false => .stuck
    | .vecvec .. | .none | .cell .. => .stuck
  | _, _ => .stuck

def symVecLen (f : Nat → SVal) : List SVal → St → Out
  | [.obj k], st => match st.obj k with
    | .vec _ _ xs _ _ => .ok (f xs.length) st
    | .vecvec _ _ _ xss _ _ => .ok (f xss.length) st
    | .none | .cell .. => .stuck
  | _, _ => .stuck

def symGuardIndex : List SVal → St → Out
  | [.obj k, .int _ i], st | [.obj k, _, .int _ i], st =>
    symVecLen (fun n => .prop .bounds (1 ≤ i ∧ i ≤ (n : Int))) [.obj k] st
  | [.obj k, .struct _ [.int _ a, .int _ b]], st =>
    symVecLen (fun n => .prop .bounds (Prim.sliceInBounds a b n)) [.obj k] st
  | _, _ => .stuck

def symRangeNext (t : IntTy) (b i : Int) (st : St) : Out :=
  .both (.hyp (i = b) (.ok .nothing st))
    (.hyp (¬i = b) (.obl .overflow "" (t.InRange (i + 1)) (.ok (.tuple [.int t (i + 1), .int t (i + 1)]) st)))

def modObjs (mods : List Nat) : Nat → List SVal → Option (List Nat)
  | _, [] => some []
  | i, v :: vs => match memN i mods, v, modObjs mods (i + 1) vs with
    | false, _, some ks => some ks
    | true, .obj k, some ks => some (k :: ks)
    | _, _, _ => none

def nonModOk (mods ks : List Nat) : Nat → List SVal → Bool
  | _, [] => true
  | i, .obj j :: vs => band (bor (memN i mods) (bnot (memN j ks))) (nonModOk mods ks (i + 1) vs)
  | i, _ :: vs => nonModOk mods ks (i + 1) vs

def havoc (mods : List Nat) : (ns : List String) → (ts : List Ty) → Nat → Ty.Ms ts →
    (Ty.Ms ts → List (List Nat) → Out) → Out
  | _, [], _, _, K => K () []
  | ns, t :: ts, i, (x, xs), K => match memN i mods, t with
    | true, .vecvec e => .refs (headD ns ++ "'_refs") fun rs => .all (headD ns ++ "'") (.vecvec e) fun y =>
        .hyp (Ty.ok (.vecvec e) y) <| havoc mods (tailL ns) ts (i + 1) xs fun ys rss => K (y, ys) (rs :: rss)
    | true, t' => .all (headD ns ++ "'") t' fun y =>
        .hyp (Ty.ok t' y) <| havoc mods (tailL ns) ts (i + 1) xs fun ys rss => K (y, ys) rss
    | false, _ => havoc mods (tailL ns) ts (i + 1) xs fun ys rss => K (x, ys) rss

def updObj (t₀ k : Nat) (st : St) : (t : Ty) → t.M → List (List Nat) → St × List (List Nat)
  | .vec e, x, rss => match st.obj k with
    | .vec _ r _ s n => (st.write k (.vec e r x s n), rss)
    | _ => (st, rss)
  | .vecvec e, x, rs :: rss => match st.obj k with
    | .vecvec _ r _ _ s _ => (st.write k (.vecvec e r rs x (reStamp s) t₀), rss)
    | _ => (st, rss)
  | .mstruct g fs, x, rss => match st.obj k with
    | .cell _ r _ s n => (st.write k (.cell g r (Ty.svals fs x) s n), rss)
    | _ => (st, rss)
  | _, _, rss => (st, rss)

def updMods (mods : List Nat) (t₀ : Nat) :
    (ts : List Ty) → Nat → List SVal → Ty.Ms ts → List (List Nat) → St → St
  | [], _, _, _, _, st => st
  | t :: ts, i, v :: vs, (x, xs), rss, st => match memN i mods, v with
    | true, .obj k => match updObj t₀ k st t x rss with
      | (st', rss') => updMods mods t₀ ts (i + 1) vs xs rss' st'
    | _, _ => updMods mods t₀ ts (i + 1) vs xs rss st
  | _ :: _, _, [], _, _, st => st

def bump (st : St) : St := ⟨st.regs, st.objs, st.wrote, st.time + 1⟩

def stampOf (fresh : Bool) (t₀ : Nat) : Stamp :=
  match fresh with
  | true => .alloc t₀
  | false => .other

def retOut (name : String) (fresh : Bool) (t₀ : Nat) (st : St) : (t : Ty) → (t.M → SVal → St → Out) → Out
  | .vec e, K => .ref (name ++ "_ref") fun ρ => .all name (.vec e) fun r =>
      K r (.obj (len st.objs)) (st.push (.vec e ρ r (stampOf fresh t₀) t₀))
  | .vecvec e, K => .ref (name ++ "_ref") fun ρ => .refs (name ++ "_refs") fun rs => .all name (.vecvec e) fun r =>
      K r (.obj (len st.objs)) (st.push (.vecvec e ρ rs r (stampOf fresh t₀) t₀))
  | .int t, K => .all name (.int t) fun r => K r (Ty.sval (.int t) r) st
  | .big, K => .all name .big fun r => K r (Ty.sval .big r) st
  | .bool, K => .all name .bool fun r => K r (Ty.sval .bool r) st
  | .float, K => .all name .float fun r => K r (Ty.sval .float r) st
  | .str, K => .all name .str fun r => K r (Ty.sval .str r) st
  | .nothing, K => K () .nothing st
  | .sym g, K => K () (.sym g) st
  | .raw, K => .all name .raw fun r => K r (Ty.sval .raw r) st
  | .tagged g e, K => .all name (.tagged g e) fun r => K r (Ty.sval (.tagged g e) r) st
  | .tuple fs, K => .all name (.tuple fs) fun r => K r (Ty.sval (.tuple fs) r) st
  | .struct g fs, K => .all name (.struct g fs) fun r => K r (Ty.sval (.struct g fs) r) st
  | .list e, K => .all name (.list e) fun r => K r (Ty.sval (.list e) r) st
  | .mstruct g fs, K => .ref (name ++ "_ref") fun ρ => .all name (.mstruct g fs) fun r =>
      K r (.obj (len st.objs)) (st.push (.cell g ρ (Ty.svals fs r) (stampOf fresh t₀) t₀))

mutual
def ReturnShape.out (fresh : Bool) (t₀ : Nat) (st : St) :
    {t : Ty} → ReturnShape t → (t.M → SVal → St → Out) → Out
  | _, .atom t track name, K => retOut name (fresh && track) t₀ st t K
  | _, .tuple fields, K => fields.out fresh t₀ st fun xs vs st' => K xs (.tuple vs) st'

def ReturnFields.out (fresh : Bool) (t₀ : Nat) (st : St) :
    {ts : List Ty} → ReturnFields ts → (Ty.Ms ts → List SVal → St → Out) → Out
  | _, .nil, K => K () [] st
  | _, .cons head tail, K => head.out fresh t₀ st fun x v st' =>
    tail.out fresh t₀ st' fun xs vs st'' => K (x, xs) (v :: vs) st''
end

def rawVec : SObj → Bool
  | .vec e _ _ _ _ => bnot (Ty.encSafe e)
  | _ => false

def apartOne (n : String) (oi oj : SObj) : Prop :=
  match distinct oi oj with
  | true => True
  | false => Obl .alias n (oi.apart oj.ref)

def apartOblFor (n : String) (st : St) (arg : Nat → Option SVal) : List (Nat × Nat) → Prop
  | [] => True
  | (a, b) :: rest => (match arg a, arg b with
      | some (.obj i), some (.obj j) => match rawVec (st.obj i) with
        | false => apartOne n (st.obj i) (st.obj j)
        | true => Obl .unsupported n False
      | _, _ => Obl .unsupported n False) ∧ apartOblFor n st arg rest

abbrev apartObl (n : String) (st : St) := apartOblFor n st st.regs.read

def specOut (sg : TSpec) (lt : Ty.Ms sg.sig.params → Out → Out) (vs : List SVal) (st : St) : Out :=
  match Ty.ofSVals st.objs sg.sig.params vs, modObjs sg.sig.mods 0 vs with
  | some xs, some ks => match nonModOk sg.sig.mods ks 0 vs with
    | true =>
      .obl .pre sg.name (requireApart sg.sig.apart (apartOblFor sg.name st (get? vs) sg.sig.apart) (sg.pre xs)) <|
        lt xs <| aliasMany st.objs ks 0 st.objs <|
        havoc sg.sig.mods sg.sig.names sg.sig.params 0 xs fun xs' rss =>
          sg.sig.shape.out sg.sig.fresh st.time
            (bump (updMods sg.sig.mods st.time sg.sig.params 0 vs xs' rss st))
            fun r v st' => .hyp (Hyp (sg.name ++ "_post") (sg.post xs xs' r)) (.ok v st')
    | false => .stuck
  | _, _ => .stuck

def symUnary (t : IntTy) (op : Int → Int) (vs : List SVal) (st : St) : Out :=
  match sameTy t vs, vs with
  | true, [.int _ a] => okI t .overflow (op a) st
  | _, _ => .stuck

def symWrap (t : IntTy) : List SVal → St → Out
  | [.int _ a], st => .ok (.int t (t.wrap a)) st
  | _, _ => .stuck

def intBits : IntTy → Nat
  | .i8 | .u8 => 8 | .i16 | .u16 => 16 | .i32 | .u32 => 32 | .i64 | .u64 => 64 | .i128 | .u128 => 128

def symBit2 (o : BitOp) (t : IntTy) : List SVal → St → Out
  | [.int _ a, .int u b], st =>
    if Nat.ble (intBits u) (intBits t) then .ok (.int t (t.wrap (o.apply t a b))) st
    else .obl .convert "" (0 ≤ b ∧ (b < t.bits ∨ t.bits ≤ b % 2 ^ t.bits))
      (.ok (.int t (t.wrap (o.apply t a b))) st)
  | _, _ => .stuck

def symBit1 (o : BitFn) (t : IntTy) : List SVal → St → Out
  | [.int _ a], st => .ok (.int t (t.wrap (o.apply t a))) st
  | _, _ => .stuck

def symToInt (t : IntTy) (vs : List SVal) (st : St) : Out :=
  match vs with
  | [.int _ a] | [.big a] => .obl .convert "" (t.InRange a) (.ok (.int t a) st)
  | _ => .stuck

def symToBig (vs : List SVal) (st : St) : Out :=
  match vs with
  | [.int _ a] | [.big a] => .ok (.big a) st
  | _ => .stuck

def symBigUnary (op : Int → Int) : List SVal → St → Out
  | [.big a], st => .ok (.big (op a)) st
  | _, _ => .stuck

def symBigPow : List SVal → St → Out
  | [.big a, .int _ n], st => .obl .domain "" (0 ≤ n) (.ok (.big (a ^ n.toNat)) st)
  | _, _ => .stuck

def symNot : List SVal → St → Out
  | [.prop k p], st => .ok (.prop k (¬p)) st
  | [.lit b], st => .ok (.lit (bnot b)) st
  | _, _ => .stuck

def symAnd : List SVal → St → Out
  | [.prop _ p, .prop _ q], st => .ok (.prop .cond (p ∧ q)) st
  | [.lit a, .lit b], st => .ok (.lit (band a b)) st
  | _, _ => .stuck

def symOr : List SVal → St → Out
  | [.prop _ p, .prop _ q], st => .ok (.prop .cond (p ∨ q)) st
  | [.lit a, .lit b], st => .ok (.lit (bor a b)) st
  | _, _ => .stuck

def symEgal : List SVal → St → Out
  | [a, b], st => match egalS st a b with
    | some v => .ok v st
    | none => .stuck
  | _, _ => .stuck

def symGuardDiv (t : IntTy) (op : Int → Int → Int) : List SVal → St → Out
  | [.int _ a, .int _ b], st => .ok (.prop .div (b ≠ 0 ∧ t.InRange (op a b))) st
  | _, _ => .stuck

def symGuardNonzero (vs : List SVal) (st : St) : Out :=
  match vs with
  | [_, .int _ b] | [_, .big b] => .ok (.prop .div (b ≠ 0)) st
  | _ => .stuck

def symGuardToInt (t : IntTy) (vs : List SVal) (st : St) : Out :=
  match vs with
  | [.int _ a] | [.big a] => .ok (.prop .convert (t.InRange a)) st
  | _ => .stuck

def symStructOfTuple (tag : Nat) (vs : List SVal) (st : St) : Out :=
  match vs with
  | [.tuple fs] => .ok (.struct tag fs) st
  | _ => .stuck

def symField (i : Nat) (vs : List SVal) (st : St) : Out :=
  match vs with
  | [.tuple ws] | [.struct _ ws] => match get? ws (i - 1) with
    | some v => .ok v st
    | none => .stuck
  | _ => .stuck

def SVal.known : SVal → Bool
  | .sym g => bnot (Nat.beq g 0)
  | .raw (.sym g) => bnot (Nat.beq g 0)
  | .val t _ => t.solid
  | _ => true

def symDefinedField (i : Nat) (vs : List SVal) (st : St) : Out :=
  match vs with
  | [.struct _ ws] => match get? ws (i - 1) with
    | some v => match SVal.known v with
      | true => .ok v st
      | false => .stuck
    | none => .stuck
  | _ => .stuck

def symStrEq : List SVal → St → Out
  | [.raw (.str a), .raw (.str b)], st => .ok (.prop .cond (a = b)) st
  | _, _ => .stuck

def symIter (i : Nat) : List SVal → St → Out
  | [.tuple ws], st => match get? ws (i - 1) with
    | some v => .obl .overflow "" (IntTy.i64.InRange ((i : Int) + 1))
        (.ok (.tuple [v, .int .i64 ((i : Int) + 1)]) st)
    | none => .stuck
  | _, _ => .stuck

def symUnitRange (t : IntTy) (vs : List SVal) (st : St) : Out :=
  match sameTy t vs, vs with
  | true, [.int _ a, .int _ b] => .ok (.struct 1 [.int t a, .int t (Max.max b (a - 1))]) st
  | _, _ => .stuck

def symRangeFirst (t : IntTy) : List SVal → St → Out
  | [.struct _ [.int s a, .int _ b]], st => match IntTy.beqL s t with
    | true => .both (.hyp (b < a) (.ok .nothing st)) (.hyp (¬b < a) (.ok (.tuple [.int t a, .int t a]) st))
    | false => .stuck
  | _, _ => .stuck

def symRangeNextA (t : IntTy) : List SVal → St → Out
  | [.struct _ [_, .int _ b], .int _ i], st => symRangeNext t b i st
  | _, _ => .stuck

def symOneTo : List SVal → St → Out
  | [.int .i64 n], st => .ok (.struct 3 [.int .i64 (Max.max n 0)]) st
  | _, _ => .stuck

def symOneToFirst : List SVal → St → Out
  | [.struct _ [.int _ b]], st =>
    .both (.hyp (b < 1) (.ok .nothing st)) (.hyp (¬b < 1) (.ok (.tuple [.int .i64 1, .int .i64 1]) st))
  | _, _ => .stuck

def symOneToNext : List SVal → St → Out
  | [.struct _ [.int _ b], .int _ i], st => symRangeNext .i64 b i st
  | _, _ => .stuck

def symVecEmpty (e : Ty) : List SVal → St → Out
  | [], st => .ref "empty_ref" fun ρ =>
    .ok (.obj (len st.objs)) (st.push (.vec e ρ [] (.alloc st.time) st.time))
  | _ :: _, _ => .stuck

mutual
def SVal.pureB : SVal → Bool
  | .obj _ => false
  | .tuple vs => SVal.puresB vs
  | .struct _ vs => SVal.puresB vs
  | _ => true

def SVal.puresB : List SVal → Bool
  | [] => true
  | v :: vs => band (SVal.pureB v) (SVal.puresB vs)
end

def SVal.undef? : SVal → Option Bool
  | .sym g => some (Nat.beq g 0)
  | .raw _ => none
  | .val t _ => if t.solid then some false else none
  | _ => some false

def isCell : SObj → Bool
  | .cell .. => true
  | _ => false

def aliasOutC (ok : SObj) (k : Nat) : Nat → List SObj → Out → Out
  | _, [], o => o
  | j, oj :: rest, o => match Nat.beq j k, bor (distinct oj ok) (bnot (isCell oj)) with
    | false, false => .obl .alias "" (oj.apartS ok) (aliasOutC ok k (j + 1) rest o)
    | _, _ => aliasOutC ok k (j + 1) rest o

def symNewMut (tag : Nat) (vs : List SVal) (st : St) : Out :=
  match SVal.puresB vs with
  | true => .ref "cell_ref" fun ρ =>
    .ok (.obj (len st.objs)) (st.push (.cell tag ρ vs (.alloc st.time) st.time))
  | false => .stuck

def _root_.Vjl.Junk.omittedTys : List (Option Junk) → List Ty
  | [] => []
  | none :: ks => Junk.omittedTys ks
  | some k :: ks => k.ty :: Junk.omittedTys ks

def _root_.Vjl.Junk.omittedTotal : List (Option Junk) → Bool
  | [] => true
  | none :: ks => Junk.omittedTotal ks
  | some k :: ks => band k.valueTotal (Junk.omittedTotal ks)

def _root_.Vjl.Junk.omittedSVals : (ks : List (Option Junk)) → Ty.Ms (Junk.omittedTys ks) → List SVal
  | [], _ => []
  | none :: ks, xs => .sym 0 :: Junk.omittedSVals ks xs
  | some k :: ks, (x, xs) => Ty.sval k.ty x :: Junk.omittedSVals ks xs

def symNewMutJunk (tag : Nat) (omitted : List (Option Junk)) (vs : List SVal) (st : St) : Out :=
  match SVal.puresB vs, Junk.omittedTotal omitted with
  | true, true => .all "junk" (.tuple (Junk.omittedTys omitted)) fun xs =>
    .hyp (Ty.oks (Junk.omittedTys omitted) xs) (.ref "cell_ref" fun ρ =>
      .ok (.obj (len st.objs))
        (st.push (.cell tag ρ (vs ++ Junk.omittedSVals omitted xs) (.alloc st.time) st.time)))
  | _, _ => .stuck

def symNewMutT (tag : Nat) : List SVal → St → Out
  | [.tuple vs], st => symNewMut tag vs st
  | _, _ => .stuck

def cellField (st : St) (i : Nat) : List SVal → Option SVal
  | [.obj k] => match st.obj k with
    | .cell _ _ fs _ _ => get? fs (i - 1)
    | _ => none
  | _ => none

def symGetMut (i : Nat) (vs : List SVal) (st : St) : Out :=
  match cellField st i vs with
  | some v => match SVal.undef? v with
    | some false => .ok v st
    | _ => .stuck
  | none => .stuck

def symIsAssigned (i : Nat) (vs : List SVal) (st : St) : Out :=
  match cellField st i vs with
  | some v => match SVal.undef? v with
    | some b => .ok (.lit (bnot b)) st
    | none => .stuck
  | none => .stuck

def symSetCell (st : St) (k i : Nat) (v : SVal) : SObj → Out
  | .cell tag r fs s n => match SVal.pureB v, Nat.blt (i - 1) (len fs) with
    | true, true => aliasOutC (st.obj k) k 0 st.objs
        (.ok v (st.write k (.cell tag r (setAt fs (i - 1) v) s n)))
    | _, _ => .stuck
  | _ => .stuck

def symSetMut (i : Nat) : List SVal → St → Out
  | [.obj k, v], st => symSetCell st k i v (st.obj k)
  | _, _ => .stuck

def mutTag (g : Nat) : SObj → Bool
  | .cell tag _ _ _ _ => Nat.beq g tag
  | _ => false

def vecTy (g : Ty) : SObj → Option Bool
  | .vec e _ _ _ _ => some (Ty.beq e g)
  | .vecvec e _ _ _ _ _ => some (Ty.beq (.vectorRef e) g)
  | .cell .. => some false
  | .none => none

def isaS (st : St) : TypeTest → SVal → Option Bool
  | .nothing, .nothing => some true
  | .bool, .lit _ => some true
  | .bool, .prop _ _ => some true
  | .int t, .int s _ => some (IntTy.beqL t s)
  | .big, .big _ => some true
  | .tuple n, .tuple vs => some (Nat.beq (len vs) n)
  | .struct g, .struct g' _ => some (Nat.beq g g')
  | .sym g, .sym g' => some (Nat.beq g g')
  | .mut g, .obj k => some (mutTag g (st.obj k))
  | .vec g, .obj k => vecTy g (st.obj k)
  | .float, .raw (.float _) | .str, .raw (.str _) => some true
  | _, .raw (.float _) | _, .raw (.str _) => some false
  | _, .raw _ => none
  | .float, .val .float _ | .str, .val .str _ => some true
  | _, .val .float _ | _, .val .str _ => some false
  | _, .val _ _ => none
  | _, _ => some false

def symIsa (t : TypeTest) : List SVal → St → Out
  | [v], st => match isaS st t v with
    | some b => .ok (.lit b) st
    | none => .stuck
  | _, _ => .stuck

def symAssert (t : TypeTest) : List SVal → St → Out
  | [v], st => match isaS st t v with
    | some true => .ok v st
    | _ => .stuck
  | _, _ => .stuck

def symVecEmptyVV (e : Ty) : List SVal → St → Out
  | [], st => .ref "empty_ref" fun ρ =>
    .ok (.obj (len st.objs)) (st.push (.vecvec e ρ [] [] (.alloc st.time) st.time))
  | _ :: _, _ => .stuck

def symId : List SVal → St → Out
  | [v], st => .ok v st
  | _, _ => .stuck

@[implicit_reducible] def dictRows (k v : IntTy) : Ty := .list (.tuple [.int k, .int v])

def dictArgs (k v : IntTy) : DictOp → List Ty
  | .empty => []
  | .size => [dictRows k v]
  | .has | .get => [dictRows k v, .int k]
  | .getDefault | .put => [dictRows k v, .int k, .int v]

def dictStep (k v : IntTy) : (op : DictOp) → Ty.Ms (dictArgs k v op) → St → Out
  | .empty, _, st => .ok (.val (dictRows k v) []) st
  | .size, (rows, _), st => .ok (.int .i64 rows.length) st
  | .has, (rows, key, _), st => .ok (.prop .cond (IntDict.has (IntDict.ofFields rows) key = true)) st
  | .get, (rows, key, _), st =>
    let xs := IntDict.ofFields rows
    .obl .bounds "" (IntDict.has xs key = true) (.ok (.int v (IntDict.get xs key 0)) st)
  | .getDefault, (rows, key, fallback, _), st =>
    .ok (.int v (IntDict.get (IntDict.ofFields rows) key fallback)) st
  | .put, (rows, key, value, _), st =>
    let xs := IntDict.ofFields rows
    let updated := IntDict.put xs key value
    .obl .overflow "" (IntDict.has xs key = true ∨ rows.length < IntDict.insertLimit k v)
      (.obl .overflow "" (IntTy.i64.InRange updated.length)
        (.ok (.val (dictRows k v) (IntDict.toFields updated)) st))

def symDict (op : DictOp) (k v : IntTy) (vs : List SVal) (st : St) : Out :=
  match Ty.ofSValsP (dictArgs k v op) vs with
  | some args => dictStep k v op args st
  | none => .stuck

def symFloat1 (step : Binary64 → St → Out) : List SVal → St → Out
  | [.raw (.float a)], st => step a st
  | _, _ => .stuck

def symFloat2 (value : Binary64 → Binary64 → SVal) : List SVal → St → Out
  | [.raw (.float a), .raw (.float b)], st => .ok (value a b) st
  | _, _ => .stuck

def symIntToFloat (make : Int → Binary64) : List SVal → St → Out
  | [.int _ n], st => .ok (.raw (.float (make n))) st
  | _, _ => .stuck

def symBoolEq : List SVal → St → Out
  | [.lit a, .lit b], st => .ok (.lit (beqB a b)) st
  | [.prop _ p, .prop _ q], st => .ok (.prop .cond (p ↔ q)) st
  | [.lit a, .prop _ q], st => .ok (.prop .cond (a = true ↔ q)) st
  | [.prop _ p, .lit b], st => .ok (.prop .cond (p ↔ b = true)) st
  | _, _ => .stuck

def symBigShift (op : Int → Nat → Int) : List SVal → St → Out
  | [.big a, .int _ n], st => .obl .domain "" (0 ≤ n) (.ok (.big (op a n.toNat)) st)
  | _, _ => .stuck

def symRangeLength : List SVal → St → Out
  | [.struct _ [.int _ a, .int _ b]], st => okI .i64 .overflow (b - a + 1) st
  | _, _ => .stuck

def SVal.str? : SVal → Option Str
  | .raw (.str a) => some a
  | _ => none

def strParts : List SVal → Option Str
  | [] => some []
  | v :: rest => match SVal.str? v, strParts rest with
    | some a, some s => some (a ++ s)
    | _, _ => none

def symStrConcat (vs : List SVal) (st : St) : Out :=
  match strParts vs with
  | some s => .ok (.raw (.str s)) st
  | none => .stuck

def symStrLength : List SVal → St → Out
  | [.raw (.str a)], st => okI .i64 .overflow ((strChars 0 a : Nat) : Int) st
  | _, _ => .stuck

def symVecFirst : List SVal → St → Out
  | [.obj k], st => symVecGet [.obj k, .int .i64 1] st
  | _, _ => .stuck

def symVecLast : List SVal → St → Out
  | [.obj k], st => match st.obj k with
    | .vec _ _ xs _ _ => symVecGet [.obj k, .int .i64 xs.length] st
    | .vecvec _ _ _ xss _ _ => symVecGet [.obj k, .int .i64 xss.length] st
    | .none | .cell .. => .stuck
  | _, _ => .stuck

def symVecReverse : List SVal → St → Out
  | [.obj k], st => match st.obj k with
    | .vec e _ xs _ _ => match Ty.solid e with
      | true => .ref "reverse_ref" fun ρ =>
        .ok (.obj (len st.objs)) (st.push (.vec e ρ xs.reverse (.alloc st.time) st.time))
      | false => .stuck
    | .vecvec e _ refs xss _ _ => .ref "reverse_ref" fun ρ =>
      .ok (.obj (len st.objs)) (st.push (.vecvec e ρ refs.reverse xss.reverse (.alloc st.time) st.time))
    | .none | .cell .. => .stuck
  | _, _ => .stuck

def symVecReverseInPlace : List SVal → St → Out
  | [.obj k], st => match st.obj k with
    | .vec e r xs s n => match Ty.solid e with
      | true => aliasOut (st.obj k) k 0 st.objs (.ok (.obj k) (st.write k (.vec e r xs.reverse s n)))
      | false => .stuck
    | .vecvec e r refs xss s _ => aliasOut (st.obj k) k 0 st.objs
      (.ok (.obj k) (st.write k (.vecvec e r refs.reverse xss.reverse (reStamp s) (st.time - 1))))
    | .none | .cell .. => .stuck
  | _, _ => .stuck

def symVecClear : List SVal → St → Out
  | [.obj k], st => match st.obj k with
    | .vec e r _ s n => aliasOut (st.obj k) k 0 st.objs (.ok (.obj k) (st.write k (.vec e r [] s n)))
    | .vecvec e r _ _ s _ => aliasOut (st.obj k) k 0 st.objs
      (.ok (.obj k) (st.write k (.vecvec e r [] [] (reStamp s) (st.time - 1))))
    | .none | .cell .. => .stuck
  | _, _ => .stuck

def intElems : SObj → Option (List Int)
  | .vec (.int _) _ xs _ _ => some xs
  | .vec .big _ xs _ _ => some xs
  | _ => none

def symVecSum (t : IntTy) : List SVal → St → Out
  | [.obj k], st => match intElems (st.obj k), t.signed with
    | some xs, true => okI t .overflow xs.sum st
    | some xs, false => .ok (.int t (t.wrap xs.sum)) st
    | none, _ => .stuck
  | _, _ => .stuck

def symVecBigSum : List SVal → St → Out
  | [.obj k], st => match intElems (st.obj k) with
    | some xs => .ok (.big xs.sum) st
    | none => .stuck
  | _, _ => .stuck

def symVecExtreme (name : String) (better : Int → Int → Prop) (t : IntTy) : List SVal → St → Out
  | [.obj k], st => match st.obj k with
    | .vec (.int u) _ xs _ _ => match IntTy.beqL u t with
      | true => .obl .bounds "" (xs ≠ []) (.all name (.int t) fun m =>
          .hyp (Hyp (name ++ "_mem") (m ∈ xs)) (.hyp (Hyp (name ++ "_bound") (∀ y ∈ xs, better y m))
            (.ok (.int t m) st)))
      | false => .stuck
    | _ => .stuck
  | _, _ => .stuck

def symVecContains : List SVal → St → Out
  | [x, .obj k], st => match SVal.toInt? x, intElems (st.obj k) with
    | some y, some xs => .ok (.prop .cond (y ∈ xs)) st
    | _, _ => .stuck
  | _, _ => .stuck

def symVecEq : List SVal → St → Out
  | [.obj j, .obj k], st => match intElems (st.obj j), intElems (st.obj k) with
    | some xs, some ys => .ok (.prop .cond (xs = ys)) st
    | _, _ => .stuck
  | _, _ => .stuck

def symExt (libs : List TSpec) (k : Nat) (vs : List SVal) (st : St) : Out :=
  match get? libs k with
  | some sg => match sg.sig.nglob, sg.sig.nest with
    | 0, [] => specOut sg (fun _ o => o) vs st
    | _, _ => .stuck
  | none => .stuck

def _root_.Vjl.PrimTag.symBase (libs : List TSpec) (p : PrimTag) (vs : List SVal) (st : St) : Out :=
  match p with
  | .id => symId vs st
  | .add t => symArith t (· + ·) vs st
  | .sub t => symArith t (· - ·) vs st
  | .mul t => symArith t (· * ·) vs st
  | .neg t => symUnary t Neg.neg vs st
  | .abs t => symUnary t (fun a => if a < 0 then -a else a) vs st
  | .div t => symDivLike t Int.tdiv vs st
  | .fld t => symDivLike t Int.fdiv vs st
  | .rem t => symRemLike t Int.tmod vs st
  | .mod t => symRemLike t Int.fmod vs st
  | .min t => symExact t (fun a b => Min.min a b) vs st
  | .max t => symExact t (fun a b => Max.max a b) vs st
  | .wrapTo t => symWrap t vs st
  | .bit2 o t => symBit2 o t vs st
  | .bit1 o t => symBit1 o t vs st
  | .toInt t => symToInt t vs st
  | .toBig => symToBig vs st
  | .lt => symCmp (· < ·) vs st
  | .le => symCmp (· ≤ ·) vs st
  | .eq => symCmp (· = ·) vs st
  | .ne => symCmp (· ≠ ·) vs st
  | .floatAdd => symFloat2 (fun a b => .raw (.float (a.add b))) vs st
  | .floatSub => symFloat2 (fun a b => .raw (.float (a.sub b))) vs st
  | .floatMul => symFloat2 (fun a b => .raw (.float (a.mul b))) vs st
  | .floatDiv => symFloat2 (fun a b => .raw (.float (a.div b))) vs st
  | .floatNeg => symFloat1 (fun a s => .ok (.raw (.float a.neg)) s) vs st
  | .floatAbs => symFloat1 (fun a s => .ok (.raw (.float a.abs)) s) vs st
  | .floatSqrt => symFloat1 (fun a s =>
      .obl .domain "" (a.less (.zero false) = false) (.ok (.raw (.float a.sqrt)) s)) vs st
  | .guardSqrt => symFloat1 (fun a s => .ok (.prop .domain (a.less (.zero false) = false)) s) vs st
  | .floatLt => symFloat2 (fun a b => .prop .cond (a.less b = true)) vs st
  | .floatLe => symFloat2 (fun a b => .prop .cond (a.lessEqual b = true)) vs st
  | .floatEq => symFloat2 (fun a b => .prop .cond (a.eqIEEE b = true)) vs st
  | .floatNe => symFloat2 (fun a b => .prop .cond (a.eqIEEE b = false)) vs st
  | .floatIsEqual => symFloat2 (fun a b => .prop .cond (a.isequal b = true)) vs st
  | .floatIsNaN => symFloat1 (fun a s => .ok (.prop .cond (a.isNaN = true)) s) vs st
  | .floatIsFinite => symFloat1 (fun a s => .ok (.prop .cond (a.isFinite = true)) s) vs st
  | .floatOfInt => symIntToFloat Binary64.ofInt vs st
  | .floatFromBits => symIntToFloat (fun n => .ofBits n.toNat.toUInt64) vs st
  | .floatDecompose => symFloat1 (fun a s =>
    .ok (.tuple [.int .i64 a.decompose.1, .int .i64 a.decompose.2.1, .int .i64 a.decompose.2.2]) s) vs st
  | .swap _ => .stuck
  | .bigAdd => symBig (· + ·) vs st
  | .bigSub => symBig (· - ·) vs st
  | .bigMul => symBig (· * ·) vs st
  | .bigNeg => symBigUnary Neg.neg vs st
  | .bigAbs => symBigUnary (fun a => if a < 0 then -a else a) vs st
  | .bigPow => symBigPow vs st
  | .bigDiv => symBigDiv Int.tdiv vs st
  | .bigRem => symBigDiv Int.tmod vs st
  | .bigFld => symBigDiv Int.fdiv vs st
  | .bigMod => symBigDiv Int.fmod vs st
  | .not => symNot vs st
  | .and => symAnd vs st
  | .or => symOr vs st
  | .egal => symEgal vs st
  | .guardDiv t => symGuardDiv t Int.tdiv vs st
  | .guardFld t => symGuardDiv t Int.fdiv vs st
  | .guardNonzero => symGuardNonzero vs st
  | .guardToInt t => symGuardToInt t vs st
  | .guardIndex => symGuardIndex vs st
  | .guardNonempty => symVecLen (fun n => .prop .bounds (n ≠ 0)) vs st
  | .tuple => .ok (.tuple vs) st
  | .struct tag => .ok (.struct tag vs) st
  | .structOfTuple tag => symStructOfTuple tag vs st
  | .field i => if i = 0 then .stuck else symField i vs st
  | .definedField i => if i = 0 then .stuck else symDefinedField i vs st
  | .strEq => symStrEq vs st
  | .indexedIterate i => if i = 0 then .stuck else symIter i vs st
  | .unitRange t => symUnitRange t vs st
  | .rangeFirst t => symRangeFirst t vs st
  | .rangeNext t => symRangeNextA t vs st
  | .oneTo => symOneTo vs st
  | .oneToFirst => symOneToFirst vs st
  | .oneToNext => symOneToNext vs st
  | .vecEmpty e => symVecEmpty e vs st
  | .vecEmptyVV e => symVecEmptyVV e vs st
  | .vecLength => symVecLen (fun n => .int .i64 (n : Int)) vs st
  | .vecIsEmpty => symVecLen (fun n => .prop .cond (n = 0)) vs st
  | .vecGet => symVecGet vs st
  | .vecIter => symVecIter vs st
  | .vecSort t => symVecSort t vs st
  | .vecSet => symVecSet vs st
  | .vecPush limit => symVecPush limit vs st
  | .vecAppend limit delta => symVecAppend limit delta vs st
  | .vecConcat => symVecConcat vs st
  | .vecCopy => symVecCopy vs st
  | .vecSlice => symVecSlice vs st
  | .vecOf e => symVecOf e vs st
  | .vecFill e => symVecFill e vs st
  | .vecJunk k => symVecJunk k vs st
  | .vecPop => symVecPop vs st
  | .newMut tag => symNewMut tag vs st
  | .newMutJunk tag omitted => symNewMutJunk tag omitted vs st
  | .newMutOfTuple tag => symNewMutT tag vs st
  | .getMut i => if i = 0 then .stuck else symGetMut i vs st
  | .setMut i => if i = 0 then .stuck else symSetMut i vs st
  | .isAssigned i => if i = 0 then .stuck else symIsAssigned i vs st
  | .isa t => symIsa t vs st
  | .assertType t => symAssert t vs st
  | .ext k => symExt libs k vs st
  | .dict op k v => symDict op k v vs st
  | .boolEq => symBoolEq vs st
  | .bigShl => symBigShift (fun a k => a * 2 ^ k) vs st
  | .bigShr => symBigShift (fun a k => a / 2 ^ k) vs st
  | .rangeLength => symRangeLength vs st
  | .strConcat => symStrConcat vs st
  | .strLength => symStrLength vs st
  | .vecSize => symVecLen (fun n => .tuple [.int .i64 (n : Int)]) vs st
  | .vecIndices => symVecLen (fun n => .struct 3 [.int .i64 (n : Int)]) vs st
  | .vecFirst => symVecFirst vs st
  | .vecLast => symVecLast vs st
  | .vecReverse => symVecReverse vs st
  | .vecReverseInPlace => symVecReverseInPlace vs st
  | .vecClear => symVecClear vs st
  | .vecSum t => symVecSum t vs st
  | .vecBigSum => symVecBigSum vs st
  | .vecMaximum t => symVecExtreme "maximum" (fun y m => y ≤ m) t vs st
  | .vecMinimum t => symVecExtreme "minimum" (fun y m => m ≤ y) t vs st
  | .vecContains => symVecContains vs st
  | .vecEq => symVecEq vs st
  | .vecUndef _ | .checked _ _ _ => .stuck

def symWrapArith (t : IntTy) (op : Int → Int → Int) (vs : List SVal) (st : St) : Out :=
  withIntPair t vs fun a b => .ok (.int t (t.wrap (op a b))) st

def symWrapUnary (t : IntTy) (op : Int → Int) (vs : List SVal) (st : St) : Out :=
  match sameTy t vs, vs with
  | true, [.int _ a] => .ok (.int t (t.wrap (op a))) st
  | _, _ => .stuck

def swapArgs : List SVal → Option (List SVal)
  | [a, b] => some [b, a]
  | _ => none

def _root_.Vjl.PrimTag.sym (libs : List TSpec) (p : PrimTag) (vs : List SVal) (st : St) : Out :=
  match p with
  | .swap q => match swapArgs vs with
    | some ws => q.symBase libs ws st
    | none => .stuck
  | .checked _ _ q => q.symBase libs vs st
  | q => q.symBase libs vs st

def _root_.Vjl.PrimTag.symW (wrap : Bool) (libs : List TSpec) (p : PrimTag) (vs : List SVal) (st : St) : Out :=
  match wrap with
  | false => p.sym libs vs st
  | true => match p with
    | .add t => symWrapArith t (· + ·) vs st
    | .sub t => symWrapArith t (· - ·) vs st
    | .mul t => symWrapArith t (· * ·) vs st
    | .neg t => symWrapUnary t Neg.neg vs st
    | .abs t => symWrapUnary t (fun a => if a < 0 then -a else a) vs st
    | q => q.sym libs vs st

end

end Vjl.Logic
