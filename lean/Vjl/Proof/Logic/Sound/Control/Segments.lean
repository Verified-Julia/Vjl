/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Control.Instructions

namespace Vjl.Logic

namespace SS

def wn (c : RCtx) (n : Nat) : RCtx := ⟨c.h₀, n, c.args, c.init, c.np⟩

theorem wn_ok {c : RCtx} (h : c.Ok) (n : Nat) : (wn c n).Ok := h

def GlobHyp (C : Ctx) (c₀ : RCtx) : Prop :=
  ∀ r, r < C.s.sig.nglob → Ty.isObj (getD C.s.sig.params (C.s.sig.gbase + r) .nothing) = true →
    C.s.sig.gbase + r < c₀.np ∧ (getD c₀.init (C.s.sig.gbase + r) .none).ref = r

theorem gObj_enc {C : Ctx} {c₀ : RCtx} {nv : Nat} {st : St} {env : Env} {h : Heap}
    (hrep : St.Rep (wn c₀ nv) st env h) (hG : GlobHyp C c₀) {r : Nat} {v : SVal}
    (hv : gObj C st r = some v) : SVal.Enc st.objs v (.ref r) := by
  unfold gObj at hv
  revert hv
  cases hb : Nat.blt r C.s.sig.nglob <;>
    cases hob : Ty.isObj (getD C.s.sig.params (C.s.sig.gbase + r) .nothing) <;>
    cases ho : st.obj (C.s.sig.gbase + r) <;> intro hv <;> (try cases hv)
  rename_i tag ρ fs s n
  obtain ⟨hlt, href⟩ := hG r (by simpa [Nat.blt_eq] using hb) hob
  have hnp := hrep.storage.paramRef _ hlt
  change (st.obj (C.s.sig.gbase + r)).ref = (getD c₀.init (C.s.sig.gbase + r) .none).ref at hnp
  rw [ho, href] at hnp
  have hk : st.objs[C.s.sig.gbase + r]? = some (.cell tag ρ fs s n) := by
    simp only [St.obj] at ho
    rw [getD_eq] at ho
    cases e : st.objs[C.s.sig.gbase + r]? with
    | none => rw [e] at ho; cases ho
    | some o => rw [e] at ho; simp only [Option.getD_some] at ho; rw [ho]
  have he := SVal.Enc.obj (objs := st.objs) hk (Or.inl rfl)
  simp only [SObj.ref] at he hnp
  rw [hnp] at he
  exact he

theorem argC_enc {C : Ctx} {c₀ : RCtx} {nv : Nat} {st : St} {env : Env} {h : Heap}
    (hrep : St.Rep (wn c₀ nv) st env h) (hG : GlobHyp C c₀) :
    ∀ {a : Arg} {v : SVal}, Arg.wfB a = true → argC C st a = some v →
      ∃ w, env.arg a = some w ∧ SVal.Enc st.objs v w := by
  intro a v hw ha
  have hr := hrep.registers
  unfold argC at ha
  split at ha
  · rename_i r
    cases hg : gObj C st r with
    | some v' =>
      rw [hg] at ha
      cases ha
      exact ⟨.ref r, rfl, gObj_enc hrep hG hg⟩
    | none =>
      rw [hg] at ha
      exact St.arg_enc hr hw ha
  · exact St.arg_enc hr hw ha

theorem argsC_enc {C : Ctx} {c₀ : RCtx} {nv : Nat} {st : St} {env : Env} {h : Heap}
    (hrep : St.Rep (wn c₀ nv) st env h) (hG : GlobHyp C c₀) :
    ∀ {as : List Arg} {vs : List SVal}, Arg.wfsB as = true → argsC C st as = some vs →
      ∃ ws, env.args as = some ws ∧ SVal.Encs st.objs vs ws
  | [], vs, _, h => by
    simp only [argsC, Option.some.injEq] at h; subst h; exact ⟨[], rfl, .nil⟩
  | a :: as, vs, hw, h => by
    simp only [argsC] at h
    simp only [Arg.wfsB, Bool.and_eq_true] at hw
    cases ha : argC C st a with
    | none => rw [ha] at h; cases h
    | some v =>
      cases has : argsC C st as with
      | none => rw [ha, has] at h; cases h
      | some vs' =>
        rw [ha, has] at h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨w, hw1, he⟩ := argC_enc hrep hG hw.1 ha
        obtain ⟨ws, hws, hes⟩ := argsC_enc hrep hG hw.2 has
        exact ⟨w :: ws, by simp [Env.args, hw1, hws], .cons he hes⟩

theorem gArgs_enc {C : Ctx} {c₀ : RCtx} {nv : Nat} {st : St} {env : Env} {h : Heap}
    (hrep : St.Rep (wn c₀ nv) st env h) (hG : GlobHyp C c₀) :
    ∀ (n k : Nat) {gs : List SVal}, gArgs C st k n = some gs → SVal.Encs st.objs gs (grefsFrom k n)
  | 0, k, gs, hg => by simp only [gArgs, Option.some.injEq] at hg; subst hg; exact .nil
  | n + 1, k, gs, hg => by
    simp only [gArgs] at hg
    cases h1 : gObj C st k with
    | none => rw [h1] at hg; cases hg
    | some v =>
      cases h2 : gArgs C st (k + 1) n with
      | none => rw [h1, h2] at hg; cases hg
      | some vs =>
        rw [h1, h2] at hg
        simp only [Option.some.injEq] at hg
        subst hg
        exact .cons (gObj_enc hrep hG h1) (gArgs_enc hrep hG n (k + 1) h2)

theorem encs_appendL {objs : List SObj} : ∀ {vs : List SVal} {ws : List Value} {gs : List SVal} {gw : List Value},
    SVal.Encs objs vs ws → SVal.Encs objs gs gw → SVal.Encs objs (appendL vs gs) (appendL ws gw)
  | [], [], _, _, .nil, hg => hg
  | _ :: _, _ :: _, _, _, .cons he hes, hg => .cons he (encs_appendL hes hg)

theorem appendL_nil {α : Type u} : ∀ (ws : List α), appendL ws [] = ws
  | [] => rfl
  | w :: ws => by simp only [appendL]; rw [appendL_nil ws]

theorem full_eq' (σ : Sig) (ws : List Value) :
    σ.full ws = appendL ws (appendL (nestArgs σ.nest ws) (grefsFrom 0 σ.nglob)) := by
  unfold Sig.full
  split
  · rename_i h1 h2; rw [h1, h2]; simp only [grefsFrom, nestArgs, appendL]
    rw [appendL_nil]
  · rfl

theorem nthV_of_get : ∀ {xs : List Value} {i : Nat} {w : Value}, xs[i]? = some w → nthV xs i = w
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, h => by simp at h; simp [nthV, h]
  | _ :: xs, i + 1, _, h => by simp only [nthV]; exact nthV_of_get (xs := xs) (by simpa using h)

theorem nthV_append_left : ∀ {xs ys : List Value} {r : Nat}, r < xs.length → nthV (xs ++ ys) r = nthV xs r
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, _, r + 1, h => by simp only [List.cons_append, nthV]; exact nthV_append_left (xs := xs) (by simpa using h)

theorem nestArgs_length : ∀ (ns : List (Nat × List Nat)) (args : List Value), (nestArgs ns args).length = ns.length
  | [], _ => rfl
  | _ :: ns, args => by simp [nestArgs, nestArgs_length ns args]

theorem nestArgs_get : ∀ {ns : List (Nat × List Nat)} {args : List Value} {j r : Nat} {p : List Nat},
    ns[j]? = some (r, p) → (nestArgs ns args)[j]? = some (valueAt (nthV args r) p)
  | [], _, _, _, _, h => by simp at h
  | (r', p') :: _, _, 0, _, _, h => by simp at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | _ :: ns, args, j + 1, _, _, h => by
    simp only [nestArgs, List.getElem?_cons_succ]
    exact nestArgs_get (ns := ns) (by simpa using h)

theorem full_eq (σ : Sig) (ws : List Value) (hn : σ.nest = []) :
    σ.full ws = appendL ws (grefsFrom 0 σ.nglob) := by
  rw [full_eq', hn]; rfl

def FrameOk (C : Ctx) (f : Nat) (fc : List Stmt) (inl : Bool) (nv : Nat) : Prop :=
  ∃ fn, get? C.R.fns f = some fn ∧ fc = fn.code ∧ nv = fn.nvars ∧ (inl = false → f = C.f) ∧
    (inl = true → specOf C.A f = none)

def QRel (c : RCtx) (st : St) (Q : SVal → St → Prop) (Q' : Value → Heap → Prop) : Prop :=
  ∀ v st' w h' env', XSt st st' → St.Rep c st' env' h' → SVal.Enc st'.objs v w → Q v st' → Q' w h'

def ERel (c : RCtx) (st : St) (E : St → Prop) (E' : Heap → Prop) : Prop :=
  ∀ st' h' env', XSt st st' → St.Rep c st' env' h' → E st' → E' h'

def XRel (c : RCtx) (st : St) (xt : Bool) (X : Bool → St → Prop) (X' : Bool → Heap → Prop) : Prop :=
  match xt with
  | true => ∀ r h', X' r h'
  | false => ∀ r st' h' env', XSt st st' → St.Rep c st' env' h' → X r st' → X' r h'

theorem XRel.mono {c : RCtx} {st st₁ : St} {xt : Bool} {X : Bool → St → Prop} {X' : Bool → Heap → Prop}
    (h : XRel c st xt X X') (hx : XSt st st₁) : XRel c st₁ xt X X' := by
  cases xt with
  | true => exact h
  | false => exact fun r st' h' env' hx' => h r st' h' env' (XSt.trans hx hx')

theorem exhaustTest_enc {objs : List SObj} {v : SVal} {w : Value} {b : Bool}
    (he : SVal.Enc objs v w) (ht : exhaustTest v = some b) : w.isExhaustion = b := by
  cases he with
  | struct hs =>
    cases hs with
    | nil =>
      simp only [exhaustTest, Option.some.injEq] at ht
      subst ht
      simp only [Value.isExhaustion]
      rename_i g
      cases hb : Nat.beq g 8
      · simp [Nat.ne_of_beq_eq_false hb]
      · simp [Nat.eq_of_beq_eq_true hb]
    | cons _ _ => simp only [exhaustTest, Option.some.injEq] at ht; subst ht; rfl
  | raw => simp [exhaustTest] at ht
  | val _ => simp [exhaustTest] at ht
  | _ => simp only [exhaustTest, Option.some.injEq] at ht; subst ht; rfl

theorem interrupt_cases {C : Ctx} {rec : SegFn} {f : Nat} {fc : List Stmt} {pc : Nat} {inl : Bool}
    {bound : Option Measure} {hs : List Nat} {st : St} {Q : SVal → St → Prop} {E : St → Prop} {xt : Bool}
    {X : Bool → St → Prop} {r : Bool} {K R' : Prop}
    (H : interrupt C rec f fc pc inl bound hs st Q E xt X r K) (htop : hs = [] → xt = true → R')
    (hres : resBranch C rec f fc pc inl bound hs st Q E xt X r → R') : R' ∧ K := by
  unfold interrupt at H
  cases hs with
  | nil =>
    cases xt with
    | true => exact ⟨htop rfl rfl, H⟩
    | false => exact ⟨hres H.1, H.2⟩
  | cons c hs' => exact ⟨hres H.1, H.2⟩

theorem interruptPrim_cases {C : Ctx} {rec : SegFn} {f : Nat} {fc : List Stmt} {pc : Nat} {inl : Bool}
    {bound : Option Measure} {hs : List Nat} {st : St} {Q : SVal → St → Prop} {E : St → Prop} {xt : Bool}
    {X : Bool → St → Prop} {p : PrimTag} {K R' : Prop}
    (H : interruptPrim C rec f fc pc inl bound hs st Q E xt X p K) (htop : hs = [] → xt = true → R')
    (hres : resBranch C rec f fc pc inl bound hs st Q E xt X (!p.multiStep) → R') :
    (p.mayExhaust = true → R') ∧ K := by
  have hb : ∀ b, bnot b = !b := fun b => by cases b <;> rfl
  unfold interruptPrim at H
  cases hm : p.mayExhaust with
  | false =>
    rw [hm] at H
    refine ⟨fun e => (by cases e), ?_⟩
    cases hs with
    | nil => cases xt <;> exact H
    | cons c hs' => exact H
  | true =>
    rw [hm] at H
    cases hs with
    | nil =>
      cases xt with
      | true => exact ⟨fun _ => htop rfl rfl, H⟩
      | false => exact ⟨fun _ => hres (hb _ ▸ H.1), H.2⟩
    | cons c hs' => exact ⟨fun _ => hres (hb _ ▸ H.1), H.2⟩

theorem exhaust_sound {ext : List Library} {P : Program} {C : Ctx} {c₀ : RCtx} (hsym : SymSound)
    (hR : C.R.Denotes ext P) (hL : LibsOk C.A.libs ext) (hc₀ : c₀.Ok) (hG : GlobHyp C c₀)
    {nv : Nat} {st : St} {env : Env} {h : Heap} {K : SVal → St → Prop}
    (hrep : St.Rep (wn c₀ nv) st env h) (H : (exhaustOut C st).run K) :
    ∃ v st', XSt st st' ∧ St.Rep (wn c₀ nv) st' env (P.exhaust h) ∧ K v st' := by
  have hcell : P.exceptionCell = C.R.cell := by rw [← hR.1]; rfl
  unfold exhaustOut at H
  cases hc : C.R.cell with
  | none =>
    rw [hc] at H
    have hex : P.exhaust h = h := by unfold Program.exhaust; rw [hcell, hc]
    exact ⟨_, _, XSt.refl st, by rw [hex]; exact hrep, H⟩
  | some r =>
    rw [hc] at H
    simp only at H
    cases hg : gObj C st r with
    | none => rw [hg] at H; exact (show False from H).elim
    | some v =>
      rw [hg] at H
      have he := gObj_enc hrep hG hg
      cases v with
      | obj k =>
        obtain ⟨o, hk, _, hw⟩ := SObj.enc_live he
        have hrr : r = o.ref := by injection hw
        have ho : st.obj k = o := getD_of_get hk
        have hH : o.Holds h := (hrep.storage.objects o (List.mem_of_getElem? hk)).1
        simp only [St.obj, ho] at H
        cases o with
        | cell g ρ fs s n0 =>
          simp only [SObj.ref] at hrr
          subst hrr
          obtain ⟨ws, hr, hes⟩ := hH
          cases fs with
          | nil => exact (show False from H).elim
          | cons x fs =>
            cases fs with
            | cons _ _ => exact (show False from H).elim
            | nil =>
              cases hg4 : Nat.beq g 4 with
              | false => simp only [hg4] at H; exact (show False from H).elim
              | true =>
                simp only [hg4] at H
                have g4 : g = 4 := Nat.eq_of_beq_eq_true hg4
                subst g4
                cases hes with
                | cons _ hnil =>
                  cases hnil
                  have H2 := Out.run_all H (All_symSetMut 1 _ st)
                  obtain ⟨w, h', hp, v', st', _, hrep', _, hK, hx⟩ := hsym _ C.A.libs (hL fun _ => false) false (wn c₀ nv)
                    (.setMut 1) [.obj k, .struct 8 []] [.ref r, Value.exhaustion] st env h _
                    (wn_ok hc₀ nv) hrep (.cons he (.cons (.struct .nil) .nil)) H2
                  simp [PrimTag.impl, Prim.setMut, hr] at hp
                  obtain ⟨_, rfl⟩ := hp
                  have hex : P.exhaust h = h.set r (.mut 4 [Value.exhaustion]) := by
                    unfold Program.exhaust; rw [hcell, hc]; dsimp only; rw [hr]; rfl
                  exact ⟨v', st', hx, by rw [hex]; exact hrep', hK⟩
        | _ => exact (show False from H).elim
      | _ => exact (show False from H).elim

theorem QRel.mono {c : RCtx} {st st₁ : St} {Q : SVal → St → Prop} {Q' : Value → Heap → Prop}
    (h : QRel c st Q Q') (hx : XSt st st₁) : QRel c st₁ Q Q' :=
  fun v st' w h' env' hx' => h v st' w h' env' (XSt.trans hx hx')

theorem ERel.mono {c : RCtx} {st st₁ : St} {E : St → Prop} {E' : Heap → Prop}
    (h : ERel c st E E') (hx : XSt st st₁) : ERel c st₁ E E' :=
  fun st' h' env' hx' => h st' h' env' (XSt.trans hx hx')

theorem nvarsOf_eq {R : RProg} {f : Nat} {fn : RFn} (h : get? R.fns f = some fn) : nvarsOf R f = fn.nvars := by
  simp [nvarsOf, h]

section

variable {ext : List Library} {P : Program} (C : Ctx) (T : Top) (c₀ : RCtx)

def CutHyp : Prop :=
  ∀ (c : TCut C.s.sig) bound hs st env h, St.Rep (wn c₀ (nvarsOf C.R C.f)) st env h → cutObl C c bound hs st →
    hs = c.toCut.handlers ∧ c.toCut.inv T.args T.h env h ∧ (∃ m, c.toCut.measure T.args T.h env h m) ∧
      ∀ m b, c.toCut.measure T.args T.h env h m → bound = some b → Measure.Lt m b

theorem sim (hsym : SymSound) (hspec : SpecOutSound) (hR : C.R.Denotes ext P) (hL : LibsOk C.A.libs ext)
    (hc₀ : c₀.Ok) (hT : T.rank = rankOf C.A C.f) (hμ : T.measure = C.μ)
    (hspecf : specOf C.A C.f = some C.s) (HK : CutHyp C T c₀) (hG : GlobHyp C c₀) :
    ∀ n f fc pc code inl bound hs st env h Q E xt X Q' E' X' nv,
      FrameOk C f fc inl nv → code = drop pc fc → St.Rep (wn c₀ nv) st env h →
      QRel (wn c₀ nv) st Q Q' → ERel (wn c₀ nv) st E E' → XRel (wn c₀ nv) st xt X X' →
      seg C n f fc pc code inl bound hs st Q E xt X →
      wp P C.A.toAnnot T n f pc inl bound hs env h Q' E' X' := by
  intro n
  induction n with
  | zero => intro f fc pc code inl bound hs st env h Q E xt X Q' E' X' nv _ _ _ _ _ _ H; exact H.elim
  | succ n ih =>
    intro f fc pc code inl bound hs st env h Q E xt X Q' E' X' nv hF hcode hrep hQ hE hX H
    obtain ⟨fn, hfn, rfl, rfl, htop, hinl⟩ := hF
    have hF : FrameOk C f fn.code inl fn.nvars := ⟨fn, hfn, rfl, rfl, htop, hinl⟩
    have hzero : ∀ r, hs = [] → xt = true →
        wpRes r hs (P.exhaust h) (fun c hs' => wp P C.A.toAnnot T n f c inl bound hs' env (P.exhaust h) Q' E' X') X' := by
      intro r h1 h2
      subst h1 h2
      cases r <;> exact hX _ _
    have hres : ∀ r, resBranch C (seg C n) f fn.code pc inl bound hs st Q E xt X r →
        wpRes r hs (P.exhaust h) (fun c hs' => wp P C.A.toAnnot T n f c inl bound hs' env (P.exhaust h) Q' E' X') X' := by
      intro r HB
      cases hs with
      | nil =>
        simp only [resBranch] at HB
        obtain ⟨_, st', hx, hrep', hXr⟩ := exhaust_sound hsym hR hL hc₀ hG hrep ((Out.run_lab _ _ _).mp HB)
        cases xt with
        | true => cases r <;> exact hX _ _
        | false => cases r <;> exact hX _ st' _ env hx hrep' hXr
      | cons c hs' =>
        cases r with
        | false => exact (show False from HB).elim
        | true =>
          simp only [resBranch] at HB
          obtain ⟨_, st', hx, hrep', hK⟩ := exhaust_sound hsym hR hL hc₀ hG hrep ((Out.run_lab _ _ _).mp HB)
          exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF rfl hrep' (hQ.mono hx) (hE.mono hx) (hX.mono hx) hK
    cases code with
    | nil =>
      change step C (seg C n) f fn.code pc [] inl bound hs st Q E xt X at H
      simp only [step] at H
      exact H.elim
    | cons s rest =>
      obtain ⟨hstmt, hrest, hmem⟩ := stmt_of_code hR.1 hfn hcode.symm
      have hwf := wf_of hR.2 hfn hmem
      subst hrest
      change step C (seg C n) f fn.code pc (s :: drop (pc + 1) fn.code) inl bound hs st Q E xt X at H
      unfold wp
      rw [hstmt]
      have hregs := hrep.registers
      cases s with
      | set d r =>
        simp only [Stmt.wfB] at hwf
        cases r with
        | arg a =>
          simp only [step] at H
          simp only [Bool.and_eq_true] at hwf
          have hd : d < fn.nvars := Nat.le_of_ble_eq_true hwf.1
          obtain ⟨HR, H⟩ := interrupt_cases H (hzero true) (hres true)
          refine ⟨HR, ?_⟩
          cases ha : argC C st a with
          | none => rw [ha] at H; exact H.elim
          | some v =>
            rw [ha] at H
            obtain ⟨w, hw, he⟩ := argC_enc hrep hG hwf.2 ha
            exact ⟨w, hw, ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF rfl (rep_set hrep he hd)
              (hQ.mono (XSt.refl st)) (hE.mono (XSt.refl st)) (hX.mono (XSt.refl st)) H⟩
        | prim p as =>
          simp only [step] at H
          simp only [Bool.and_eq_true] at hwf
          have hd : d < fn.nvars := Nat.le_of_ble_eq_true hwf.1
          cases has : argsC C st as with
          | none => rw [has] at H; exact H.elim
          | some vs =>
            rw [has] at H
            obtain ⟨ws, hws, hes⟩ := argsC_enc hrep hG hwf.2 has
            obtain ⟨HR, H⟩ := interruptPrim_cases H (hzero _) (hres _)
            replace H := (Out.run_lab (lineOf C f pc) _ (p.symW (memN C.f C.A.wraps) C.A.libs vs st)).mp H
            have H2 := Out.run_all H (All_symW (memN C.f C.A.wraps) C.A.libs p vs st)
            refine ⟨ws, hws, fun o => ?_⟩
            obtain ⟨w, h', hp, v, st', _, hrep', hev, hK, hx⟩ :=
              hsym _ C.A.libs (hL o) (memN C.f C.A.wraps) (wn c₀ fn.nvars) p vs ws st env h _ hc₀ hrep hes H2
            have hext : P.externalsAt o = ext.map fun e => e o := by rw [← hR.1]; rfl
            rw [← hext] at hp
            exact ⟨w, h', hp, ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF rfl (rep_set hrep' hev hd)
              (hQ.mono hx) (hE.mono hx) (hX.mono hx) hK, HR⟩
        | call g as =>
          simp only [step] at H
          simp only [Bool.and_eq_true] at hwf
          have hd : d < fn.nvars := Nat.le_of_ble_eq_true hwf.1
          cases has : argsC C st as with
          | none => rw [has] at H; exact H.elim
          | some vs =>
            rw [has] at H
            obtain ⟨ws, hws, hes⟩ := argsC_enc hrep hG hwf.2 has
            dsimp only
            rw [spec_toAnnot]
            cases hsg : specOf C.A g with
            | some sg =>
              rw [hsg] at H
              simp only at H
              cases hs with
              | cons c hs' => exact (show False from H).elim
              | nil =>
              cases xt with
              | false => exact (show False from H).elim
              | true =>
              refine ⟨ws, hws, hzero true rfl rfl, ?_⟩
              simp only at H
              cases hns : sg.sig.nest with
              | cons _ _ => rw [hns] at H; exact H.elim
              | nil =>
              rw [hns] at H
              cases hgs : gArgs C st 0 sg.sig.nglob with
              | none => rw [hgs] at H; exact H.elim
              | some gs =>
              rw [hgs] at H
              replace H := (Out.run_lab (lineOf C f pc) _ _).mp H
              simp only [Option.map]
              have H2 := Out.run_all H (All_specOut sg _ (fun _ _ h => All_callLt h) (appendL vs gs))
              have hes' := encs_appendL hes (gArgs_enc hrep hG sg.sig.nglob 0 hgs)
              rw [← full_eq _ _ hns] at hes'
              obtain ⟨hpre, hL', hpost⟩ := hspec (wn c₀ fn.nvars) sg
                (fun xs => callLt C g sg (sg.variant xs)) (fun xs => CallLt C.A.toAnnot T g (sg.variant xs))
                _ _ st env h _ (fun _ _ _ h => run_callLt hT hμ (rank_toAnnot C.A) h) hc₀ hrep hes' H2
              refine ⟨hpre, ?_, ?_, ?_, fun r h' => by cases r <;> exact hX _ _⟩
              · obtain ⟨xs, hxs, _⟩ := hpre
                exact ⟨_, xs, hxs, rfl⟩
              · rintro m ⟨xs, hxs, rfl⟩
                exact hL' xs hxs
              · intro w h' hpo
                obtain ⟨v, st', _, hrep', hev, hK, hx⟩ := hpost w h' hpo
                exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF rfl (rep_set hrep' hev hd) (hQ.mono hx)
                  (hE.mono hx) (hX.mono hx) hK
            | none =>
              rw [hsg] at H
              simp only [Option.map]
              cases hg : fnOf C.R g with
              | none => rw [hg] at H; exact H.elim
              | some gfn =>
                rw [hg] at H
                obtain ⟨HR, H⟩ := interrupt_cases H (hzero true) (hres true)
                refine ⟨ws, hws, HR, ?_⟩
                rw [entry_eq hR.1 hg]
                refine ih g gfn.code 0 gfn.code true bound [] (st.enter vs) (Env.init gfn.nvars ws) h _ _ _ _ _ _ _
                  gfn.nvars ⟨gfn, hg, rfl, rfl, by simp, fun _ => hsg⟩ rfl (rep_enter (c := wn c₀ fn.nvars) _ hrep hes)
                  ?_ ?_ ?_ H
                · intro v st' w h' env' hx hrep' hev hQc
                  have hx' : XSt st st' := hx
                  have hr2 : St.Rep (wn c₀ fn.nvars) (st'.leave st) env h' :=
                    rep_leave hrep hrep'.storage rfl hx'
                  exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF rfl (rep_set hr2 hev hd) (hQ.mono hx')
                    (hE.mono hx') (hX.mono hx') hQc
                · intro st' h' env' hx hrep' hEc
                  have hx' : XSt st st' := hx
                  have hr2 : St.Rep (wn c₀ fn.nvars) (st'.leave st) env h' :=
                    rep_leave hrep hrep'.storage rfl hx'
                  cases hs with
                  | nil => exact hE (st'.leave st) h' env hx' hr2 hEc
                  | cons c hs' =>
                    exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF rfl hr2 (hQ.mono hx') (hE.mono hx') (hX.mono hx') hEc
                · cases hs with
                  | nil =>
                    cases xt with
                    | true => intro r h'; cases r <;> exact hX _ _
                    | false =>
                      intro r st' h' env' hx hrep' hXc
                      have hx' : XSt st st' := hx
                      have hr2 : St.Rep (wn c₀ fn.nvars) (st'.leave st) env h' :=
                        rep_leave hrep hrep'.storage rfl hx'
                      cases r <;> exact hX _ (st'.leave st) h' env hx' hr2 hXc
                  | cons c hs' =>
                    intro r st' h' env' hx hrep' hXc
                    have hx' : XSt st st' := hx
                    have hr2 : St.Rep (wn c₀ fn.nvars) (st'.leave st) env h' :=
                      rep_leave hrep hrep'.storage rfl hx'
                    cases r with
                    | false => exact (show False from hXc).elim
                    | true =>
                      exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF rfl hr2 (hQ.mono hx') (hE.mono hx')
                        (hX.mono hx') hXc
      | goto t =>
        simp only [step] at H
        exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF rfl hrep hQ hE hX H
      | gotoIfNot c t =>
        simp only [step] at H
        simp only [Stmt.wfB] at hwf
        cases hc : argC C st c with
        | none => rw [hc] at H; exact H.elim
        | some v =>
          rw [hc] at H
          obtain ⟨w, hw, he⟩ := argC_enc hrep hG hwf hc
          cases v with
          | lit b =>
            cases he
            refine ⟨b, hw, ?_⟩
            cases b
            · exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF rfl hrep hQ hE hX H
            · exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF rfl hrep hQ hE hX H
          | prop k p =>
            cases he with
            | prop hb =>
              rename_i b
              refine ⟨b, hw, ?_⟩
              simp only at H
              split at H
              · obtain ⟨hp, H⟩ := H
                have hb' := hb.2 hp
                subst hb'
                exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF rfl hrep hQ hE hX (H hp)
              · cases b
                · have hnp : ¬p := fun hp => by have := hb.2 hp; cases this
                  exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF rfl hrep hQ hE hX (H.2 hnp)
                · exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF rfl hrep hQ hE hX (H.1 (hb.1 rfl))
          | _ => exact H.elim
      | ret a =>
        simp only [step] at H
        simp only [Stmt.wfB] at hwf
        obtain ⟨HR, H⟩ := interrupt_cases H (hzero true) (hres true)
        refine ⟨HR, ?_⟩
        cases ha : argC C st a with
        | none => rw [ha] at H; exact H.elim
        | some v =>
          rw [ha] at H
          obtain ⟨w, hw, he⟩ := argC_enc hrep hG hwf ha
          exact ⟨w, hw, hQ v st w h env (XSt.refl st) hrep he H⟩
      | cut keep =>
        simp only [step] at H
        simp only [Stmt.wfB] at hwf
        have hk : keep.length = fn.nvars := beq_true_iff.1 hwf
        have hr2 := rep_restrict hrep hk
        cases inl with
        | true =>
          simp only at H
          rw [cut_none (hinl rfl)]
          exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF rfl hr2 hQ hE hX H
        | false =>
          have hf := htop rfl
          subst hf
          simp only at H
          rw [cut_toAnnot hspecf]
          cases hl : lookupCut pc C.s.cuts with
          | none =>
            rw [hl] at H
            exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF rfl hr2 hQ hE hX H
          | some c =>
            rw [hl] at H
            simp only [Option.map]
            rw [← nvarsOf_eq hfn] at hr2
            exact ⟨trivial, HK c bound hs _ _ _ hr2 H⟩
      | throw _ =>
        simp only [step] at H
        obtain ⟨HR, H⟩ := interrupt_cases H (hzero true) (hres true)
        refine ⟨HR, ?_⟩
        cases hs with
        | nil => exact hE st h env (XSt.refl st) hrep H
        | cons c hs' => exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF rfl hrep hQ hE hX H
      | rethrow a _ =>
        simp only [step] at H
        simp only [Stmt.wfB] at hwf
        cases ha : argC C st a with
        | none => rw [ha] at H; exact H.elim
        | some v =>
          rw [ha] at H
          obtain ⟨HR, H⟩ := interrupt_cases H (hzero true) (hres true)
          obtain ⟨w, hw, he⟩ := argC_enc hrep hG hwf ha
          refine ⟨w, hw, HR, fun hx => ?_⟩
          cases ht : exhaustTest v with
          | none => rw [ht] at H; exact H.elim
          | some b =>
            rw [ht] at H
            have hb := exhaustTest_enc he ht
            cases b with
            | true => rw [hx] at hb; cases hb
            | false =>
              simp only at H
              cases hs with
              | nil => exact hE st h env (XSt.refl st) hrep H
              | cons c hs' => exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF rfl hrep hQ hE hX H
      | enter c =>
        simp only [step] at H
        exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF rfl hrep hQ hE hX H
      | leave k =>
        simp only [step] at H
        exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF rfl hrep hQ hE hX H
      | fail =>
        simp only [step] at H
        exact H.elim

end

end SS

end Vjl.Logic
