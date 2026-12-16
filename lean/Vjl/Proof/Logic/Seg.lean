/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sym

namespace Vjl.Logic

noncomputable section

structure Ctx where
  R : RProg
  A : TAnnot
  f : Nat
  s : TSpec
  xs₀ : Ty.Ms s.sig.params
  μ : Measure

def specOf (A : TAnnot) (g : Nat) : Option TSpec :=
  match get? A.specs g with
  | some (some s) => some s
  | _ => none

def fnOf (R : RProg) (g : Nat) : Option RFn := get? R.fns g

def nvarsOf (R : RProg) (g : Nat) : Nat :=
  match get? R.fns g with
  | some fn => fn.nvars
  | none => 0

def rankOf (A : TAnnot) (g : Nat) : Nat := getD A.ranks g 0

def lookupCut {σ : Sig} (pc : Nat) : List (Nat × TCut σ) → Option (TCut σ)
  | [] => none
  | (p, c) :: rest => match Nat.beq pc p with
    | true => some c
    | false => lookupCut pc rest

def idxOf (i : Nat) : List Nat → Option Nat
  | [] => none
  | m :: ms => match Nat.beq i m with
    | true => some 0
    | false => match idxOf i ms with
      | some j => some (j + 1)
      | none => none

def lineOf (C : Ctx) (f pc : Nat) : String :=
  match get? C.R.fns f with
  | some fn => getD fn.lines pc ""
  | none => ""

def guardThrow : Bool → List Nat → List Stmt → Bool
  | false, [], .throw _ :: _ => true
  | _, _, _ => false

def callLt (C : Ctx) (g : Nat) (sg : TSpec) (m : Measure) (o : Out) : Out :=
  match Nat.blt (rankOf C.A g) (rankOf C.A C.f) with
  | true => o
  | false => match Nat.beq (rankOf C.A g) (rankOf C.A C.f) with
    | true => .obl .variant sg.name (Measure.Lt m C.μ) o
    | false => .obl .variant sg.name False o

def cur1 (objs : List SObj) : (t : Ty) → Nat → t.M → Option t.M
  | .vec e, i, _ => (getD objs i .none).vecAs e
  | .vecvec e, i, _ => (getD objs i .none).vecvecAs e
  | .mstruct g fs, i, _ => (getD objs i .none).cellAs g fs
  | .int _, _, x => some x
  | .big, _, x => some x
  | .bool, _, x => some x
  | .float, _, x => some x
  | .str, _, x => some x
  | .nothing, _, x => some x
  | .sym _, _, x => some x
  | .tagged _ _, _, x | .raw, _, x => some x
  | .tuple _, _, x => some x
  | .struct _ _, _, x => some x
  | .list _, _, x => some x

def curAll (objs : List SObj) : (ts : List Ty) → Nat → Ty.Ms ts → Option (Ty.Ms ts)
  | [], _, _ => some ()
  | t :: ts, i, (x, xs) => match cur1 objs t i x, curAll objs ts (i + 1) xs with
    | some y, some ys => some (y, ys)
    | _, _ => none

def modCur (params : List Ty) (objs : List SObj) :
    (mods : List Nat) → Option (Ty.Ms (map (fun i => getD params i .nothing) mods))
  | [] => some ()
  | i :: is => match Ty.ofObj (getD params i .nothing) (getD objs i .none), modCur params objs is with
    | some y, some ys => some (y, ys)
    | _, _ => none

def msGet (t : Ty) : (ts : List Ty) → Ty.Ms ts → Nat → Option t.M
  | [], _, _ => none
  | t' :: _, (x, _), 0 => match h : Ty.beq t' t with
    | true => some (castT (congrArg Ty.M (Ty.eq_of_beq t' t h)) x)
    | false => none
  | _ :: ts, (_, xs), i + 1 => msGet t ts xs i

def Ty.isObj : Ty → Bool
  | .vec _ | .vecvec _ | .mstruct _ _ => true
  | _ => false

def SVal.setAt : SVal → List Nat → SVal → SVal
  | _, [], u => u
  | .tuple vs, k :: p, u => .tuple (vs.set k (SVal.setAt (getD vs k .nothing) p u))
  | .struct g vs, k :: p, u => .struct g (vs.set k (SVal.setAt (getD vs k .nothing) p u))
  | v, _ :: _, _ => v

def nestPatch (params : List Ty) (base i : Nat) : Nat → List (Nat × List Nat) → SVal → SVal
  | _, [], v => v
  | j, (r, p) :: ns, v => nestPatch params base i (j + 1) ns
      (match Nat.beq r i, Nat.blt r base, Ty.isObj (getD params (base + j) .nothing) with
       | true, true, true => v.setAt p (.obj (base + j))
       | _, _, _ => v)

def mvVal (k : Nat) : MV → SVal
  | ⟨.vec _, _, _⟩ => .obj k
  | ⟨.vecvec _, _, _⟩ => .obj k
  | ⟨.mstruct _ _, _, _⟩ => .obj k
  | ⟨t, x, _⟩ => Ty.sval t x

def pval (σ : Sig) (i : Nat) (m : MV) : SVal := nestPatch σ.params σ.nreal i 0 σ.nest (mvVal i m)

def nestRoot (σ : Sig) (i : Nat) : Bool := σ.nest.any fun n => Nat.beq n.1 i

def paramChk (σ : Sig) (xs₀ : Ty.Ms σ.params) (st : St) (i : Nat) (v : SVal) : Option Prop :=
  match Ty.isObj (getD σ.params i .nothing), v with
  | true, .obj k => match Nat.beq k i with
    | true => some True
    | false => none
  | true, _ => none
  | false, _ => match nestRoot σ i, msGet (getD σ.params i .nothing) σ.params xs₀ i with
    | true, some x => some (Obl .param "" (v = pval σ i ⟨_, x, Ty.noRef _⟩))
    | true, none => none
    | false, _ => match Ty.ofSVal st.objs (getD σ.params i .nothing) v,
        msGet (getD σ.params i .nothing) σ.params xs₀ i with
      | some y, some x => some (Obl .param "" (y = x))
      | _, _ => none

def liveOf (σ : Sig) (xs₀ : Ty.Ms σ.params) (st : St) :
    (live : List (Nat × String × Live)) → Option (Ty.Ms (Live.tys live) × Prop)
  | [] => some ((), True)
  | (slot, _, .param i) :: rest => match st.regs.read slot, liveOf σ xs₀ st rest with
    | some v, some (ys, P) => match paramChk σ xs₀ st i v with
      | some Q => some (ys, Q ∧ P)
      | none => none
    | _, _ => none
  | (slot, _, .val t) :: rest => match st.regs.read slot with
    | some v => match Ty.ofSVal st.objs t v, liveOf σ xs₀ st rest with
      | some y, some (ys, P) => some ((y, ys), P)
      | _, _ => none
    | none => none
  | (slot, _, .fresh t) :: rest => match st.regs.read slot with
    | some (.obj k) => match Ty.ofSVal st.objs t (.obj k), liveOf σ xs₀ st rest with
      | some y, some (ys, P) => match (st.obj k).stamp.isNew with
        | true => some ((y, ys), P)
        | false => some ((y, ys), Obl .fresh "" False ∧ P)
      | _, _ => none
    | _ => none

def measObl (n : String) (m : Measure) : Option Measure → Prop
  | some μ => Obl .measure n (Measure.Lt m μ)
  | none => True

def apartHyp (st : St) : List (Nat × Nat) → Prop
  | [] => True
  | (a, b) :: rest => (match st.regs.read a, st.regs.read b with
      | some (.obj i), some (.obj j) => (st.obj i).apart (st.obj j).ref
      | _, _ => True) ∧ apartHyp st rest

def cutObl (C : Ctx) (c : TCut C.s.sig) (bound : Option Measure) (hs : List Nat) (st : St) : Prop :=
  match allIn C.s.sig.mods st.wrote with
  | false => Obl .modifies c.name False
  | true => match beqNs hs c.handlers, Nat.ble c.nvars (nvarsOf C.R C.f) with
    | true, true => match modCur C.s.sig.params st.objs C.s.sig.mods, liveOf C.s.sig C.xs₀ st c.live with
      | some cur, some (ys, P) =>
        P ∧ Obl .inv c.name (c.inv C.xs₀ cur ys) ∧ Obl .frame c.name (c.frame C.xs₀ cur ys) ∧
          measObl c.name (c.measure C.xs₀ cur ys) bound ∧ apartObl c.name st c.apart
      | _, _ => Obl .unsupported c.name False
    | _, _ => Obl .unsupported c.name False

def postQ (C : Ctx) (v : SVal) (st : St) : Prop :=
  match allIn C.s.sig.mods st.wrote with
  | false => Obl .modifies "" False
  | true => match curAll st.objs C.s.sig.params 0 C.xs₀, C.s.sig.shape.read st.objs v,
      (!C.s.sig.fresh || C.s.sig.shape.freshOk st v) with
    | some cur, some r, true => Obl .post "" (Ret r (C.s.post C.xs₀ cur r))
    | _, _, false => Obl .fresh "" False
    | _, _, _ => Obl .unsupported "" False

def gObj (C : Ctx) (st : St) (r : Nat) : Option SVal :=
  match Nat.blt r C.s.sig.nglob, Ty.isObj (getD C.s.sig.params (C.s.sig.gbase + r) .nothing),
      st.obj (C.s.sig.gbase + r) with
  | true, true, .cell .. => some (.obj (C.s.sig.gbase + r))
  | _, _, _ => none

def argC (C : Ctx) (st : St) : Arg → Option SVal
  | .const (.ref r) => match gObj C st r with
    | some v => some v
    | none => st.arg (.const (.ref r))
  | a => st.arg a

def argsC (C : Ctx) (st : St) : List Arg → Option (List SVal)
  | [] => some []
  | a :: as => match argC C st a, argsC C st as with
    | some v, some vs => some (v :: vs)
    | _, _ => none

def gArgs (C : Ctx) (st : St) (k : Nat) : Nat → Option (List SVal)
  | 0 => some []
  | n + 1 => match gObj C st k, gArgs C st (k + 1) n with
    | some v, some vs => some (v :: vs)
    | _, _ => none

abbrev SegFn : Type 1 :=
  Nat → List Stmt → Nat → List Stmt → Bool → Option Measure → List Nat → St → (SVal → St → Prop) →
    (St → Prop) → Bool → (Bool → St → Prop) → Prop

def exhaustTest : SVal → Option Bool
  | .struct g [] => some (Nat.beq g 8)
  | .struct _ (_ :: _) => some false
  | .int _ _ => some false
  | .big _ => some false
  | .lit _ => some false
  | .prop _ _ => some false
  | .nothing => some false
  | .sym _ => some false
  | .tuple _ => some false
  | .obj _ => some false
  | .raw _ => none
  | .val _ _ => none

def exhaustOut (C : Ctx) (st : St) : Out :=
  match C.R.cell with
  | none => .ok .nothing st
  | some r => match gObj C st r with
    | some (.obj k) => match st.obj k with
      | .cell g _ [_] _ _ => match Nat.beq g 4 with
        | true => symSetMut 1 [.obj k, .struct 8 []] st
        | false => .stuck
      | _ => .stuck
    | _ => .stuck

def resBranch (C : Ctx) (rec : SegFn) (f : Nat) (fc : List Stmt) (pc : Nat) (inl : Bool)
    (bound : Option Measure) (hs : List Nat) (st : St) (Q : SVal → St → Prop) (E : St → Prop)
    (xt : Bool) (X : Bool → St → Prop) (r : Bool) : Prop :=
  match hs, r with
  | [], r => ((exhaustOut C st).lab (lineOf C f pc)).run fun _ st' => X r st'
  | c :: hs', true => ((exhaustOut C st).lab (lineOf C f pc)).run fun _ st' =>
      rec f fc c (drop c fc) inl bound hs' st' Q E xt X
  | _ :: _, false => Obl .unsupported ("exhausted" ++ lineOf C f pc) False

def interrupt (C : Ctx) (rec : SegFn) (f : Nat) (fc : List Stmt) (pc : Nat) (inl : Bool)
    (bound : Option Measure) (hs : List Nat) (st : St) (Q : SVal → St → Prop) (E : St → Prop)
    (xt : Bool) (X : Bool → St → Prop) (r : Bool) (K : Prop) : Prop :=
  match hs, xt with
  | [], true => K
  | _, _ => resBranch C rec f fc pc inl bound hs st Q E xt X r ∧ K

def interruptPrim (C : Ctx) (rec : SegFn) (f : Nat) (fc : List Stmt) (pc : Nat) (inl : Bool)
    (bound : Option Measure) (hs : List Nat) (st : St) (Q : SVal → St → Prop) (E : St → Prop)
    (xt : Bool) (X : Bool → St → Prop) (p : PrimTag) (K : Prop) : Prop :=
  match hs, xt with
  | [], true => K
  | _, _ => match p.mayExhaust with
    | true => resBranch C rec f fc pc inl bound hs st Q E xt X (bnot p.multiStep) ∧ K
    | false => K

def calleeXt (hs : List Nat) (xt : Bool) : Bool :=
  match hs with
  | [] => xt
  | _ :: _ => false

def step (C : Ctx) (rec : SegFn) : SegFn := fun f fc pc code inl bound hs st Q E xt X =>
    match code with
    | [] => Obl .unsupported (lineOf C f pc) False
    | .set d r :: rest =>
      match r with
      | .arg a => interrupt C rec f fc pc inl bound hs st Q E xt X true (match argC C st a with
        | some v => rec f fc (pc + 1) rest inl bound hs (st.set d v) Q E xt X
        | none => Obl .unsupported (lineOf C f pc) False)
      | .prim p as => match argsC C st as with
        | some vs => interruptPrim C rec f fc pc inl bound hs st Q E xt X p
            (((p.symW (memN C.f C.A.wraps) C.A.libs vs st).lab (lineOf C f pc)).run fun v st' =>
              rec f fc (pc + 1) rest inl bound hs (st'.set d v) Q E xt X)
        | none => Obl .unsupported (lineOf C f pc) False
      | .call g as => match argsC C st as with
        | some vs => match specOf C.A g with
          | some sg => match hs, xt with
            | [], true => match sg.sig.nest, gArgs C st 0 sg.sig.nglob with
              | [], some gs => ((specOut sg (fun xs => callLt C g sg (sg.variant xs)) (appendL vs gs) st).lab
                  (lineOf C f pc)).run fun v st' => rec f fc (pc + 1) rest inl bound hs (st'.set d v) Q E xt X
              | _, _ => Obl .unsupported (lineOf C f pc) False
            | _, _ => Obl .unsupported ("exhausted" ++ lineOf C f pc) False
          | none => match fnOf C.R g with
            | some gfn => interrupt C rec f fc pc inl bound hs st Q E xt X true
                (rec g gfn.code 0 gfn.code true bound [] (st.enter vs)
                  (fun v st' => rec f fc (pc + 1) rest inl bound hs ((st'.leave st).set d v) Q E xt X)
                  (fun st' => match hs with
                    | c :: hs' => rec f fc c (drop c fc) inl bound hs' (st'.leave st) Q E xt X
                    | [] => E (st'.leave st))
                  (calleeXt hs xt)
                  (fun r st' => match hs, r with
                    | [], r => X r (st'.leave st)
                    | c :: hs', true => rec f fc c (drop c fc) inl bound hs' (st'.leave st) Q E xt X
                    | _ :: _, false => Obl .unsupported ("exhausted" ++ lineOf C f pc) False))
            | none => False
        | none => Obl .unsupported (lineOf C f pc) False
    | .goto t :: _ => rec f fc t (drop t fc) inl bound hs st Q E xt X
    | .gotoIfNot c t :: rest => match argC C st c with
      | some (.lit true) => rec f fc (pc + 1) rest inl bound hs st Q E xt X
      | some (.lit false) => rec f fc t (drop t fc) inl bound hs st Q E xt X
      | some (.prop k p) => match guardThrow inl hs (drop t fc) with
        | true => Obl k (lineOf C f pc) p ∧ (p → rec f fc (pc + 1) rest inl bound hs st Q E xt X)
        | false => (p → rec f fc (pc + 1) rest inl bound hs st Q E xt X) ∧
            (¬p → rec f fc t (drop t fc) inl bound hs st Q E xt X)
      | _ => Obl .unsupported (lineOf C f pc) False
    | .ret a :: _ => interrupt C rec f fc pc inl bound hs st Q E xt X true (match argC C st a with
      | some v => Q v st
      | none => Obl .unsupported (lineOf C f pc) False)
    | .cut keep :: rest => match inl with
      | true => rec f fc (pc + 1) rest inl bound hs (st.restrict keep) Q E xt X
      | false => match lookupCut pc C.s.cuts with
        | some c => cutObl C c bound hs (st.restrict keep)
        | none => rec f fc (pc + 1) rest inl bound hs (st.restrict keep) Q E xt X
    | .throw _ :: _ => interrupt C rec f fc pc inl bound hs st Q E xt X true (match hs with
      | c :: hs' => rec f fc c (drop c fc) inl bound hs' st Q E xt X
      | [] => E st)
    | .rethrow a _ :: _ => match argC C st a with
      | some v => interrupt C rec f fc pc inl bound hs st Q E xt X true (match exhaustTest v with
        | some true => True
        | some false => match hs with
          | c :: hs' => rec f fc c (drop c fc) inl bound hs' st Q E xt X
          | [] => E st
        | none => Obl .unsupported (lineOf C f pc) False)
      | none => Obl .unsupported (lineOf C f pc) False
    | .enter c :: rest => rec f fc (pc + 1) rest inl bound (c :: hs) st Q E xt X
    | .leave k :: rest => rec f fc (pc + 1) rest inl bound (drop k hs) st Q E xt X
    | .fail :: _ => Obl .unsupported (lineOf C f pc) False

def seg (C : Ctx) (fuel : Nat) : SegFn :=
  Nat.rec (motive := fun _ => SegFn) (fun _ _ _ _ _ _ _ _ _ _ _ _ => Obl .fuel "" False)
    (fun _ rec => step C rec) fuel

def mvObj (stamp : Stamp) : MV → SObj
  | ⟨.vec e, x, r⟩ => .vec e r x stamp 0
  | ⟨.vecvec e, x, (r, rs)⟩ => .vecvec e r rs x stamp 0
  | ⟨.mstruct g fs, x, r⟩ => .cell g r (Ty.svals fs x) stamp 0
  | _ => .none

def mvIsObj (m : MV) : Bool := Ty.isObj m.ty

def regsOf (σ : Sig) : Nat → List MV → List (Nat × SVal)
  | _, [] => []
  | i, m :: ms => (i, pval σ i m) :: regsOf σ (i + 1) ms

def takeL {α : Type u} : Nat → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs => x :: takeL n xs

def St.init (σ : Sig) (ms : List MV) : St := ⟨regsOf σ 0 (takeL σ.nreal ms), map (mvObj .entry) ms, [], 1⟩

def dummyMV : MV := ⟨.nothing, (), ()⟩

def withContent : MV → MV → SObj
  | ⟨.vec e, _, r⟩, ⟨.vec e', y, _⟩ => match (SObj.vec e' 0 y .entry 0).vecAs e with
    | some y' => .vec e r y' .entry 0
    | none => .none
  | ⟨.vecvec e, _, (r, _)⟩, ⟨.vecvec e', y, (_, rs)⟩ =>
    match (SObj.vecvec e' 0 [] y .entry 0).vecvecAs e with
    | some y' => .vecvec e r rs y' .other 0
    | none => .none
  | ⟨.mstruct _ _, _, r⟩, ⟨.mstruct g' fs', y, _⟩ => .cell g' r (Ty.svals fs' y) .entry 0
  | _, _ => .none

def paramObjs (mods : List Nat) (cms : List MV) : Nat → List MV → List SObj
  | _, [] => []
  | i, m :: ms => (match idxOf i mods with
      | none => mvObj .entry m
      | some j => withContent m (getD cms j dummyMV)) :: paramObjs mods cms (i + 1) ms

def objMods (params : List Ty) : List Nat → List Nat
  | [] => []
  | i :: is => match Ty.isObj (getD params i .nothing) with
    | true => i :: objMods params is
    | false => objMods params is

def liveSt (σ : Sig) (ms : List MV) : List (Nat × String × Live) → List MV → Nat → List (Nat × SVal) × List SObj
  | [], _, _ => ([], [])
  | (slot, _, .param i) :: rest, lms, k => match liveSt σ ms rest lms k with
    | (rs, os) => ((slot, pval σ i (getD ms i dummyMV)) :: rs, os)
  | (slot, _, .val _) :: rest, m :: lms, k => match mvIsObj m with
    | true => match liveSt σ ms rest lms (k + 1) with
      | (rs, os) => ((slot, .obj k) :: rs, mvObj .other m :: os)
    | false => match liveSt σ ms rest lms k with
      | (rs, os) => ((slot, mvVal 0 m) :: rs, os)
  | (slot, _, .fresh _) :: rest, m :: lms, k => match mvIsObj m with
    | true => match liveSt σ ms rest lms (k + 1) with
      | (rs, os) => ((slot, .obj k) :: rs, mvObj .fresh m :: os)
    | false => match liveSt σ ms rest lms k with
      | (rs, os) => ((slot, mvVal 0 m) :: rs, os)
  | _ :: _, [], _ => ([], [])

def St.atCut (σ : Sig) (ms cms : List MV) (live : List (Nat × String × Live)) (lms : List MV) : St :=
  match liveSt σ ms live lms (len ms) with
  | (rs, os) => ⟨rs, appendL (paramObjs σ.mods cms 0 ms) os, objMods σ.params σ.mods, 1⟩

def GRef (k : Nat) : MV → Prop
  | ⟨.mstruct _ _, _, r⟩ => r = k
  | _ => True

def GRefs : Nat → Nat → List MV → Prop
  | _, _, [] => True
  | n + 1, k, _ :: ms => GRefs n k ms
  | 0, k, m :: ms => GRef k m ∧ GRefs 0 (k + 1) ms

def entryPre (s : TSpec) (xs : Ty.Ms s.sig.params) (ms : List MV) : Prop :=
  requireApart s.sig.apart (apartHyp (St.init s.sig ms) s.sig.apart) (Hyp "pre" (s.pre xs))

def entryVC (R : RProg) (A : TAnnot) (f : Nat) (s : TSpec) (fn : RFn) : Prop :=
  Ty.Bind s.sig.names s.sig.params fun xs ms => MV.oks ms → GRefs s.sig.gbase 0 ms → entryPre s xs ms →
    seg ⟨R, A, f, s, xs, s.variant xs⟩ A.fuel f fn.code 0 fn.code false none [] (St.init s.sig ms)
      (postQ ⟨R, A, f, s, xs, s.variant xs⟩) (fun _ => False) true (fun _ _ => True)

def liveParamsOk (n : Nat) : List (Nat × String × Live) → Bool
  | [] => true
  | (_, _, .param i) :: rest => band (Nat.blt i n) (liveParamsOk n rest)
  | (_, _, .val _) :: rest => liveParamsOk n rest
  | (_, _, .fresh _) :: rest => liveParamsOk n rest

def allObj (params : List Ty) : List Nat → Bool
  | [] => true
  | i :: is => band (Ty.isObj (getD params i .nothing)) (allObj params is)

def cutVC (R : RProg) (A : TAnnot) (f : Nat) (s : TSpec) (fn : RFn) (pc : Nat) (c : TCut s.sig) : Prop :=
  match band (Nat.ble fn.nvars c.nvars) (liveParamsOk (len s.sig.params) c.live) with
  | true =>
    Ty.Bind (namesOr c.entry s.sig.names) s.sig.params fun xs ms => MV.oks ms → GRefs s.sig.gbase 0 ms →
      entryPre s xs ms →
      Ty.Bind s.sig.modNames s.sig.modTys fun cur cms => MV.oks cms →
        Ty.Bind (Live.names c.live) (Live.tys c.live) fun ys lms => MV.oks lms → Hyp "frame" (c.frame xs cur ys) →
          Hyp "inv" (c.inv xs cur ys) → apartHyp (St.atCut s.sig ms cms c.live lms) c.apart →
          seg ⟨R, A, f, s, xs, s.variant xs⟩ A.fuel f fn.code (pc + 1) (drop (pc + 1) fn.code) false
            (some (c.measure xs cur ys)) c.handlers (St.atCut s.sig ms cms c.live lms)
            (postQ ⟨R, A, f, s, xs, s.variant xs⟩) (fun _ => False) true (fun _ _ => True)
  | false => Obl .unsupported c.name False

def cutsVC (R : RProg) (A : TAnnot) (f : Nat) (s : TSpec) (fn : RFn) : List (Nat × TCut s.sig) → Prop
  | [] => True
  | (pc, c) :: rest => Seg c.name (cutVC R A f s fn pc c) ∧ cutsVC R A f s fn rest

def SVC (R : RProg) (A : TAnnot) (f : Nat) : Prop :=
  match get? A.specs f, get? R.fns f with
  | some (some s), some fn => match allObj s.sig.params s.sig.mods with
    | true => Seg "entry" (entryVC R A f s fn) ∧ cutsVC R A f s fn s.cuts
    | false => Obl .unsupported "mods" False
  | some (some _), none => False
  | _, _ => True

def SVC.part (R : RProg) (A : TAnnot) (f k : Nat) : Prop :=
  match get? A.specs f, get? R.fns f with
  | some (some s), some fn => match allObj s.sig.params s.sig.mods with
    | true => match k with
      | 0 => Seg "entry" (entryVC R A f s fn)
      | j + 1 => match get? s.cuts j with
        | some (pc, c) => Seg c.name (cutVC R A f s fn pc c)
        | none => True
    | false => SVC R A f
  | _, _ => SVC R A f

end

end Vjl.Logic
