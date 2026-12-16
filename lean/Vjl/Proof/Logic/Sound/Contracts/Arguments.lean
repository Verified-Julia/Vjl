/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Control.Segments

namespace Vjl.Logic

namespace SS

def MVHoldT (h : Heap) (w : Value) : (t : Ty) → t.M → t.RM → Prop
  | .vec e, x, r => w = .ref r ∧ IsVec h r (Ty.enc e) (Ty.ok e) x e
  | .vecvec e, x, rr => w = .ref rr.1 ∧ IsVecVec h rr.1 rr.2 (Ty.enc e) (Ty.ok e) x e
  | .int t, x, _ => Ty.Holds h (.int t) w x
  | .big, x, _ => Ty.Holds h .big w x
  | .bool, x, _ => Ty.Holds h .bool w x
  | .float, x, _ => Ty.Holds h .float w x
  | .str, x, _ => Ty.Holds h .str w x
  | .nothing, x, _ => Ty.Holds h .nothing w x
  | .sym g, x, _ => Ty.Holds h (.sym g) w x
  | .tagged g t, x, _ => Ty.Holds h (.tagged g t) w x
  | .raw, x, _ => Ty.Holds h .raw w x
  | .tuple fs, x, _ => Ty.Holds h (.tuple fs) w x
  | .struct g fs, x, _ => Ty.Holds h (.struct g fs) w x
  | .list e, x, _ => Ty.Holds h (.list e) w x
  | .mstruct g fs, x, r => w = .ref r ∧ h[r]? = some (.mut g (Ty.encs fs x)) ∧ Ty.oks fs x

def MVHold (h : Heap) (w : Value) (m : MV) : Prop := MVHoldT h w m.ty m.val m.ref

def MVs : (ts : List Ty) → Ty.Ms ts → List MV → Prop
  | [], _, ms => ms = []
  | t :: ts, (x, xs), ms => ∃ r ms', ms = ⟨t, x, r⟩ :: ms' ∧ MVs ts xs ms'

def MVsHold (h : Heap) (ts : List Ty) (ws : List Value) (xs : Ty.Ms ts) (ms : List MV) : Prop :=
  MVs ts xs ms ∧ ws.length = ms.length ∧ ∀ (i : Nat) (m : MV) (w : Value), ms[i]? = some m → ws[i]? = some w → MVHold h w m

theorem isObj_false_pure {t : Ty} (h : Ty.isObj t = false) : t.isPure = true := by
  cases t <;> first | rfl | cases h

theorem holdT_holds {h : Heap} {w : Value} : ∀ {t : Ty} {x : t.M} {r : t.RM}, MVHoldT h w t x r → Ty.Holds h t w x
  | .vec _, _, r, H => ⟨r, H.1, H.2⟩
  | .vecvec _, _, rr, H => ⟨rr.1, rr.2, H.1, H.2⟩
  | .int _, _, _, H => H
  | .big, _, _, H => H
  | .bool, _, _, H => H
  | .float, _, _, H => H
  | .str, _, _, H => H
  | .nothing, _, _, H => H
  | .sym _, _, _, H => H
  | .tagged _ _, _, _, H => H
  | .raw, _, _, H => H
  | .tuple _, _, _, H => H
  | .struct _ _, _, _, H => H
  | .list _, _, _, H => H
  | .mstruct _ _, _, r, H => ⟨r, H.1, H.2⟩

theorem holds_holdT {h : Heap} {w : Value} : ∀ {t : Ty} {x : t.M}, Ty.Holds h t w x → ∃ r, MVHoldT h w t x r
  | .vec _, _, ⟨r, h1, h2⟩ => ⟨r, h1, h2⟩
  | .vecvec _, _, ⟨r, rs, h1, h2⟩ => ⟨(r, rs), h1, h2⟩
  | .int _, _, H => ⟨(), H⟩
  | .big, _, H => ⟨(), H⟩
  | .bool, _, H => ⟨(), H⟩
  | .float, _, H => ⟨(), H⟩
  | .str, _, H => ⟨(), H⟩
  | .nothing, _, H => ⟨(), H⟩
  | .sym _, _, H => ⟨(), H⟩
  | .tagged _ _, _, H => ⟨(), H⟩
  | .raw, _, H => ⟨(), H⟩
  | .tuple _, _, H => ⟨(), H⟩
  | .struct _ _, _, H => ⟨(), H⟩
  | .list _, _, H => ⟨(), H⟩
  | .mstruct _ _, _, ⟨r, h1, h2⟩ => ⟨r, h1, h2⟩

theorem forallRef_elim (n : String) : ∀ (t : Ty) (K : t.RM → Prop), Ty.forallRef n t K → ∀ r, K r
  | .vec _, _, H, r => H r
  | .vecvec _, _, H, (r, rs) => H r rs
  | .int _, _, H, () => H
  | .big, _, H, () => H
  | .bool, _, H, () => H
  | .float, _, H, () => H
  | .str, _, H, () => H
  | .nothing, _, H, () => H
  | .sym _, _, H, () => H
  | .tagged _ _, _, H, () => H
  | .raw, _, H, () => H
  | .tuple _, _, H, () => H
  | .struct _ _, _, H, () => H
  | .list _, _, H, () => H
  | .mstruct _ _, _, H, r => H r

theorem bind_elim : ∀ (ns : List String) (ts : List Ty) (K : Ty.Ms ts → List MV → Prop) (xs : Ty.Ms ts)
    (ms : List MV), Ty.Bind ns ts K → MVs ts xs ms → K xs ms
  | _, [], K, (), ms, H, hm => by cases hm; exact H
  | ns, t :: ts, K, (x, xs), ms, H, ⟨r, ms', e, hm⟩ => by
    subst e
    exact bind_elim (tailL ns) ts _ xs ms' (forallRef_elim (headD ns) t _ H r x) hm

theorem mvs_length : ∀ {ts : List Ty} {xs : Ty.Ms ts} {ms : List MV}, MVs ts xs ms → ms.length = ts.length
  | [], _, _, h => by cases h; rfl
  | _ :: _, (_, _), _, ⟨_, _, e, h⟩ => by subst e; simp [mvs_length h]

theorem mvs_get : ∀ {ts : List Ty} {xs : Ty.Ms ts} {ms : List MV}, MVs ts xs ms →
    ∀ {i : Nat} {m : MV}, ms[i]? = some m → Ty.Ms.nth ts xs i = some ⟨m.ty, m.val⟩
  | [], _, _, h, _, _, hm => by cases h; simp at hm
  | _ :: _, (_, _), _, ⟨_, _, e, _⟩, 0, _, hm => by subst e; simp at hm; subst hm; rfl
  | _ :: _, (_, _), _, ⟨_, _, e, h⟩, i + 1, _, hm => by
    subst e; simp at hm; exact mvs_get h hm

theorem mvs_oks_of : ∀ (ms : List MV), (∀ m ∈ ms, m.ok) → MV.oks ms
  | [], _ => trivial
  | m :: ms, h => ⟨h m (by simp), mvs_oks_of ms fun m' hm => h m' (by simp [hm])⟩

theorem mvsHold_oks {h : Heap} {ts : List Ty} {ws : List Value} {xs : Ty.Ms ts} {ms : List MV}
    (H : MVsHold h ts ws xs ms) : MV.oks ms := by
  apply mvs_oks_of
  intro m hm
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  have hw : i < ws.length := by rw [H.2.1]; exact hi
  have := H.2.2 i ms[i] ws[i] (by simp [hi]) (by simp [hw])
  exact holds_ok (holdT_holds this)

theorem holdsAll_mvsHold {h : Heap} : ∀ {ts : List Ty} {ws : List Value} {xs : Ty.Ms ts},
    Ty.HoldsAll h ts ws xs → ∃ ms, MVsHold h ts ws xs ms
  | [], ws, _, H => ⟨[], rfl, by cases H; rfl, by simp⟩
  | t :: ts, ws, (x, xs), ⟨w, ws', e, hw, H⟩ => by
    subst e
    obtain ⟨ms, hm, hl, hh⟩ := holdsAll_mvsHold H
    obtain ⟨r, hr⟩ := holds_holdT hw
    refine ⟨⟨t, x, r⟩ :: ms, ⟨r, ms, rfl, hm⟩, by simp [hl], ?_⟩
    intro i m w' him hiw
    cases i with
    | zero => simp at him hiw; subst him hiw; exact hr
    | succ i => simp at him hiw; exact hh i m w' him hiw

theorem mvsHold_holdsAll {h : Heap} : ∀ {ts : List Ty} {ws : List Value} {xs : Ty.Ms ts} {ms : List MV},
    MVsHold h ts ws xs ms → Ty.HoldsAll h ts ws xs
  | [], ws, _, ms, ⟨hm, hl, _⟩ => by cases hm; show ws = []; simpa using hl
  | t :: ts, ws, (x, xs), ms, ⟨⟨r, ms', e, hm⟩, hl, hh⟩ => by
    subst e
    cases ws with
    | nil => simp at hl
    | cons w ws =>
      refine ⟨w, ws, rfl, holdT_holds (hh 0 _ w rfl rfl), mvsHold_holdsAll ⟨hm, by simpa using hl, ?_⟩⟩
      intro i m w' h1 h2
      exact hh (i + 1) m w' (by simpa using h1) (by simpa using h2)

theorem nth_lt : ∀ {ts : List Ty} {xs : Ty.Ms ts} {i : Nat} {p : Σ t : Ty, t.M},
    Ty.Ms.nth ts xs i = some p → i < ts.length
  | [], _, _, _, h => by simp [Ty.Ms.nth] at h
  | _ :: _, (_, _), 0, _, _ => by simp
  | _ :: ts, (_, xs), i + 1, _, h => by simpa using nth_lt (ts := ts) (xs := xs) (i := i) h

theorem nth_of_mvsHold {h : Heap} {ts : List Ty} {ws : List Value} {xs : Ty.Ms ts} {ms : List MV}
    (H : MVsHold h ts ws xs ms) {i : Nat} {t : Ty} {x : t.M} (hn : Ty.Ms.nth ts xs i = some ⟨t, x⟩) :
    ∃ r w, ms[i]? = some ⟨t, x, r⟩ ∧ ws[i]? = some w ∧ MVHoldT h w t x r := by
  have hi : i < ms.length := by rw [mvs_length H.1]; exact nth_lt hn
  have hm := mvs_get H.1 (List.getElem?_eq_getElem hi)
  rw [hn] at hm
  have hw : i < ws.length := by rw [H.2.1]; exact hi
  have hh := H.2.2 i ms[i] ws[i] (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hw)
  have e1 : ms[i]? = some ms[i] := List.getElem?_eq_getElem hi
  revert hh hm e1
  generalize ms[i] = m
  intro hm hh e1
  obtain ⟨mt, mv, mr⟩ := m
  simp only [Option.some.injEq, Sigma.mk.injEq] at hm
  obtain ⟨rfl, hv⟩ := hm
  cases hv
  exact ⟨mr, ws[i], e1, List.getElem?_eq_getElem hw, hh⟩

theorem nth_getD : ∀ {ts : List Ty} {xs : Ty.Ms ts} {i : Nat} {t : Ty} {x : t.M},
    Ty.Ms.nth ts xs i = some ⟨t, x⟩ → getD ts i .nothing = t
  | [], _, _, _, _, h => by simp [Ty.Ms.nth] at h
  | _ :: _, (_, _), 0, _, _, h => by
    simp only [Ty.Ms.nth, Option.some.injEq, Sigma.mk.injEq] at h; exact h.1
  | _ :: ts, (_, xs), i + 1, _, _, h => nth_getD (ts := ts) (xs := xs) (i := i) h

def NestArgs (σ : Sig) (args : List Value) : Prop :=
  ∀ j r p, σ.nest[j]? = some (r, p) → r < σ.nreal →
    args[σ.nreal + j]? = some (valueAt (nthV args r) p)

structure Top0 (σ : Sig) (c₀ : RCtx) (xs₀ : Ty.Ms σ.params) (ms : List MV) : Prop where
  holds : MVsHold c₀.h₀ σ.params c₀.args xs₀ ms
  init : c₀.init = ms.map (mvObj .entry)
  np : c₀.np = ms.length
  mods : allObj σ.params σ.mods = true
  nest : NestArgs σ c₀.args

theorem Encs_set {objs : List SObj} : ∀ {vs : List SVal} {ws : List Value} (k : Nat) (u : SVal),
    SVal.Encs objs vs ws → (∀ w, ws[k]? = some w → SVal.Enc objs u w) → SVal.Encs objs (vs.set k u) ws
  | [], [], _, _, .nil, _ => .nil
  | _ :: _, w :: _, 0, _, .cons _ hs, H => .cons (H w rfl) hs
  | _ :: _, _ :: _, k + 1, u, .cons he hs, H => .cons he (Encs_set k u hs fun w hw => H w (by simpa using hw))

theorem Encs_get' {objs : List SObj} : ∀ {vs : List SVal} {ws : List Value} {k : Nat} {w : Value},
    SVal.Encs objs vs ws → ws[k]? = some w → SVal.Enc objs (getD vs k .nothing) w
  | [], [], _, _, .nil, h => by simp at h
  | _ :: _, _ :: _, 0, _, .cons he _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact he
  | _ :: vs, _ :: _, k + 1, _, .cons _ hs, h => by
    have := Encs_get' hs (by simpa using h)
    simpa [getD] using this

theorem setAt_enc {objs : List SObj} {u : SVal} : ∀ (p : List Nat) {v : SVal} {w : Value},
    SVal.Enc objs v w → SVal.Enc objs u (valueAt w p) → SVal.Enc objs (v.setAt p u) w
  | [], _, _, _, hu => hu
  | k :: p, v, w, hv, hu => by
    cases hv with
    | tuple hs =>
      refine .tuple (Encs_set k _ hs fun w' hw' => setAt_enc p (Encs_get' hs hw') ?_)
      simp only [valueAt] at hu
      rw [nthV_of_get hw'] at hu
      exact hu
    | struct hs =>
      refine .struct (Encs_set k _ hs fun w' hw' => setAt_enc p (Encs_get' hs hw') ?_)
      simp only [valueAt] at hu
      rw [nthV_of_get hw'] at hu
      exact hu
    | int h => exact .int h
    | big => exact .big
    | lit => exact .lit
    | prop h => exact .prop h
    | nothing => exact .nothing
    | sym => exact .sym
    | obj hk hl => exact .obj hk hl
    | raw => exact .raw
    | val h => exact .val h

theorem nestPatch_enc {objs : List SObj} {params : List Ty} {args : List Value} {base i : Nat} {w : Value}
    (hO : ∀ k w', Ty.isObj (getD params k .nothing) = true → args[k]? = some w' → SVal.Enc objs (.obj k) w')
    (hi : args[i]? = some w) :
    ∀ (ns : List (Nat × List Nat)) (j : Nat) {v : SVal},
      (∀ j' r p, ns[j']? = some (r, p) → r < base →
        args[base + (j + j')]? = some (valueAt (nthV args r) p)) →
      SVal.Enc objs v w → SVal.Enc objs (nestPatch params base i j ns v) w
  | [], _, _, _, hv => hv
  | (r, p) :: ns, j, v, hN, hv => by
    simp only [nestPatch]
    refine nestPatch_enc hO hi ns (j + 1) (fun j' r' p' h hr => ?_) ?_
    · have := hN (j' + 1) r' p' (by simpa using h) hr
      rw [show j + 1 + j' = j + (j' + 1) by lia]
      exact this
    · split
      · rename_i hb hlt hob
        have hr : r = i := Nat.eq_of_beq_eq_true hb
        subst hr
        have ha := hN 0 r p rfl (by simpa [Nat.blt_eq] using hlt)
        rw [nthV_of_get hi, Nat.add_zero] at ha
        exact setAt_enc p hv (hO _ _ hob ha)
      · exact hv

theorem mvObj_ne {s : Stamp} : ∀ {m : MV}, Ty.isObj m.ty = true → mvObj s m ≠ .none
  | ⟨.vec _, _, _⟩, _ => by simp [mvObj]
  | ⟨.vecvec _, _, (_, _)⟩, _ => by simp [mvObj]
  | ⟨.mstruct _ _, _, _⟩, _ => by simp [mvObj]
  | ⟨.int _, _, _⟩, h | ⟨.big, _, _⟩, h | ⟨.bool, _, _⟩, h | ⟨.float, _, _⟩, h | ⟨.str, _, _⟩, h
  | ⟨.nothing, _, _⟩, h | ⟨.sym _, _, _⟩, h | ⟨.tagged _ _, _, _⟩, h | ⟨.raw, _, _⟩, h
  | ⟨.tuple _, _, _⟩, h | ⟨.struct _ _, _, _⟩, h | ⟨.list _, _, _⟩, h => by cases h

theorem mvVal_obj {i : Nat} : ∀ {m : MV}, Ty.isObj m.ty = true → mvVal i m = .obj i
  | ⟨.vec _, _, _⟩, _ => rfl
  | ⟨.vecvec _, _, _⟩, _ => rfl
  | ⟨.mstruct _ _, _, _⟩, _ => rfl
  | ⟨.int _, _, _⟩, h => by cases h
  | ⟨.big, _, _⟩, h => by cases h
  | ⟨.bool, _, _⟩, h => by cases h
  | ⟨.float, _, _⟩, h => by cases h
  | ⟨.str, _, _⟩, h => by cases h
  | ⟨.nothing, _, _⟩, h => by cases h
  | ⟨.sym _, _, _⟩, h => by cases h
  | ⟨.tagged _ _, _, _⟩, h => by cases h
  | ⟨.raw, _, _⟩, h => by cases h
  | ⟨.tuple _, _, _⟩, h => by cases h
  | ⟨.struct _ _, _, _⟩, h => by cases h
  | ⟨.list _, _, _⟩, h => by cases h

theorem mvVal_pure {i : Nat} : ∀ {t : Ty} {x : t.M} {r : t.RM}, Ty.isObj t = false → mvVal i ⟨t, x, r⟩ = Ty.sval t x
  | .vec _, _, _, h | .vecvec _, _, _, h | .mstruct _ _, _, _, h => by cases h
  | .int _, _, _, _ | .big, _, _, _ | .bool, _, _, _ | .float, _, _, _ | .str, _, _, _ | .nothing, _, _, _
  | .sym _, _, _, _ | .tagged _ _, _, _, _ | .raw, _, _, _ | .tuple _, _, _, _ | .struct _ _, _, _, _
  | .list _, _, _, _ => rfl

theorem mvObj_isNew (m : MV) : (mvObj .entry m).stamp.isNew = false := by
  obtain ⟨t, x, r⟩ := m
  cases t <;> rfl

theorem getD_map_entry {ms : List MV} {i : Nat} (hi : i < ms.length) :
    getD (ms.map (mvObj .entry)) i .none = mvObj .entry ms[i] := by
  rw [getD_eq]; simp [hi]

theorem Top0.ok {σ : Sig} {c₀ : RCtx} {xs₀ : Ty.Ms σ.params} {ms : List MV} (top : Top0 σ c₀ xs₀ ms) :
    c₀.Ok := by
  refine ⟨by rw [top.np, top.init]; simp, fun i hi => ?_⟩
  rw [top.np] at hi
  rw [top.init, getD_map_entry hi]
  exact mvObj_isNew _

theorem allObj_iff (params : List Ty) : ∀ (mods : List Nat),
    allObj params mods = true ↔ ∀ i ∈ mods, Ty.isObj (getD params i .nothing) = true
  | [] => by simp [allObj]
  | i :: is => by
    simp only [allObj, List.mem_cons, forall_eq_or_imp]
    rw [← allObj_iff params is]
    cases Ty.isObj (getD params i .nothing) <;> simp [band]

theorem isObj_getD {params : List Ty} {i : Nat} (h : Ty.isObj (getD params i .nothing) = true) :
    i < params.length := by
  rcases Nat.lt_or_ge i params.length with hi | hi
  · exact hi
  · rw [getD_eq, List.getElem?_eq_none hi] at h; cases h

theorem mvObj_obj {h : Heap} {w : Value} : ∀ {m : MV}, MVHold h w m → Ty.isObj m.ty = true →
    w = .ref (mvObj .entry m).ref ∧ (mvObj .entry m) ≠ .none ∧ (mvObj .entry m).Holds h
  | ⟨.vec _, _, _⟩, H, _ => ⟨H.1, by simp [mvObj], H.2⟩
  | ⟨.vecvec _, _, (_, _)⟩, H, _ => ⟨H.1, by simp [mvObj], H.2⟩
  | ⟨.int _, _, _⟩, _, h => by cases h
  | ⟨.big, _, _⟩, _, h => by cases h
  | ⟨.bool, _, _⟩, _, h => by cases h
  | ⟨.float, _, _⟩, _, h => by cases h
  | ⟨.str, _, _⟩, _, h => by cases h
  | ⟨.nothing, _, _⟩, _, h => by cases h
  | ⟨.sym _, _, _⟩, _, h => by cases h
  | ⟨.tagged _ _, _, _⟩, _, h => by cases h
  | ⟨.raw, _, _⟩, _, h => by cases h
  | ⟨.tuple _, _, _⟩, _, h => by cases h
  | ⟨.struct _ _, _, _⟩, _, h => by cases h
  | ⟨.list _, _, _⟩, _, h => by cases h
  | ⟨.mstruct _ _, _, _⟩, H, _ => ⟨H.1, by simp [mvObj], ⟨_, H.2.1, Ty.svals_encs [] _ _ H.2.2⟩⟩

theorem mvObj_pure {s : Stamp} : ∀ {m : MV}, Ty.isObj m.ty = false → mvObj s m = .none
  | ⟨.vec _, _, _⟩, h => by cases h
  | ⟨.vecvec _, _, _⟩, h => by cases h
  | ⟨.mstruct _ _, _, _⟩, h => by cases h
  | ⟨.int _, _, _⟩, _ => rfl
  | ⟨.big, _, _⟩, _ => rfl
  | ⟨.bool, _, _⟩, _ => rfl
  | ⟨.float, _, _⟩, _ => rfl
  | ⟨.str, _, _⟩, _ => rfl
  | ⟨.nothing, _, _⟩, _ => rfl
  | ⟨.sym _, _, _⟩, _ => rfl
  | ⟨.tagged _ _, _, _⟩, _ => rfl
  | ⟨.raw, _, _⟩, _ => rfl
  | ⟨.tuple _, _, _⟩, _ => rfl
  | ⟨.struct _ _, _, _⟩, _ => rfl
  | ⟨.list _, _, _⟩, _ => rfl

theorem top_obj {σ : Sig} {c₀ : RCtx} {xs₀ : Ty.Ms σ.params} {ms : List MV} (top : Top0 σ c₀ xs₀ ms)
    {k : Nat} (hk : Ty.isObj (getD σ.params k .nothing) = true) :
    ∃ m, ms[k]? = some m ∧ Ty.isObj m.ty = true ∧ getD c₀.init k .none = mvObj .entry m ∧ k < c₀.np ∧
      c₀.args[k]? = some (.ref (mvObj .entry m).ref) ∧ (mvObj .entry m).Holds c₀.h₀ := by
  have hk' : k < ms.length := by rw [mvs_length top.holds.1]; exact isObj_getD hk
  have hw : k < c₀.args.length := by rw [top.holds.2.1]; exact hk'
  have hn := mvs_get top.holds.1 (List.getElem?_eq_getElem hk')
  have ht := nth_getD hn
  rw [ht] at hk
  have hh := top.holds.2.2 k ms[k] c₀.args[k] (List.getElem?_eq_getElem hk') (List.getElem?_eq_getElem hw)
  obtain ⟨e, -, hho⟩ := mvObj_obj hh hk
  refine ⟨ms[k], List.getElem?_eq_getElem hk', hk, by rw [top.init, getD_map_entry hk'],
    by rw [top.np]; exact hk', by rw [List.getElem?_eq_getElem hw, e], hho⟩

theorem Frame.mono' {h h' : Heap} {S S' : List Nat} (H : Frame h h' S) (hS : ∀ r ∈ S, r ∈ S') :
    Frame h h' S' := ⟨H.1, fun r hr hn => H.2 r hr fun hm => hn (hS r hm)⟩

theorem frame_of {σ : Sig} {c₀ : RCtx} {xs₀ : Ty.Ms σ.params} {ms : List MV} (top : Top0 σ c₀ xs₀ ms)
    {nv : Nat} {st : St} {h : Heap} (H : St.HeapRep (wn c₀ nv) st h) (hw : allIn σ.mods st.wrote = true) :
    Frame c₀.h₀ h (σ.modRefs c₀.args) := by
  refine Frame.mono' H.frame ?_
  intro r hr
  simp only [List.mem_map] at hr
  obtain ⟨k, hk, rfl⟩ := hr
  have hkm : k ∈ σ.mods := (allIn_iff _ _).1 hw k hk
  have hob := (allObj_iff _ _).1 top.mods k hkm
  obtain ⟨m, _, _, hinit, hnp, harg, _⟩ := top_obj top hob
  have href := H.paramRef k hnp
  simp only [wn] at href
  rw [href, hinit]
  unfold Sig.modRefs
  rw [List.mem_filterMap]
  exact ⟨k, hkm, by rw [harg]⟩

theorem cur1_pure {objs : List SObj} {t : Ty} {i : Nat} {x : t.M} (h : Ty.isObj t = false) :
    cur1 objs t i x = some x := by
  cases t <;> first | rfl | cases h

theorem cur1_obj {objs : List SObj} {t : Ty} {i : Nat} {x : t.M} (h : Ty.isObj t = true) :
    cur1 objs t i x = Ty.ofObj t (getD objs i .none) := by
  cases t <;> first | rfl | cases h

theorem get_of_getD {objs : List SObj} {k : Nat} {o : SObj} (h : getD objs k .none = o) (hn : o ≠ .none) :
    objs[k]? = some o := by
  rw [getD_eq] at h
  cases e : objs[k]? with
  | none => rw [e] at h; exact absurd h.symm hn
  | some o' => rw [e] at h; simp at h; rw [h]

theorem curAll_holds {objs : List SObj} {h₀ h : Heap} (hobj : ∀ o ∈ objs, o.Holds h) :
    ∀ (ts : List Ty) (k : Nat) (ws : List Value) (xs : Ty.Ms ts) (ms : List MV) (cur : Ty.Ms ts),
      MVsHold h₀ ts ws xs ms →
      (∀ j m, ms[j]? = some m → Ty.isObj m.ty = true → (getD objs (k + j) .none).ref = (mvObj .entry m).ref) →
      curAll objs ts k xs = some cur → Ty.HoldsAll h ts ws cur
  | [], _, ws, _, _, (), H, _, _ => by
    obtain ⟨hm, hl, _⟩ := H
    cases hm
    show ws = []
    simpa using hl
  | t :: ts, k, ws, (x, xs), ms, (y, ys), ⟨⟨r, ms', e, hm⟩, hl, hh⟩, href, hc => by
    subst e
    cases ws with
    | nil => simp at hl
    | cons w ws =>
      simp only [curAll] at hc
      split at hc
      · rename_i y' ys' h1 h2
        simp only [Option.some.injEq, Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        refine ⟨w, ws, rfl, ?_, curAll_holds hobj ts (k + 1) ws xs ms' _
          ⟨hm, by simpa using hl, fun i m w' a b => hh (i + 1) m w' (by simpa using a) (by simpa using b)⟩
          (fun j m a b => by rw [show k + 1 + j = k + (j + 1) by lia]; exact href (j + 1) m (by simpa using a) b)
          h2⟩
        have hw := hh 0 ⟨t, x, r⟩ w rfl rfl
        cases ho : Ty.isObj t with
        | false =>
          rw [cur1_pure ho] at h1
          cases h1
          exact (Ty.holds_pure (isObj_false_pure ho)).2 ((Ty.holds_pure (isObj_false_pure ho)).1 (holdT_holds hw))
        | true =>
          have hr0 := href 0 ⟨t, x, r⟩ rfl ho
          rw [Nat.add_zero] at hr0
          rw [cur1_obj ho] at h1
          cases t with
          | vec e =>
            obtain ⟨r', s', n', ho'⟩ := SObj.vecAs_eq h1
            rw [ho'] at hr0
            have hm' := get_of_getD ho' (by simp)
            have := hobj _ (List.mem_of_getElem? hm')
            exact ⟨r, hw.1, by simp only [SObj.ref, mvObj] at hr0; rw [← hr0]; exact this⟩
          | vecvec e =>
            obtain ⟨r', refs', s', n', ho'⟩ := SObj.vecvecAs_eq h1
            rw [ho'] at hr0
            have hm' := get_of_getD ho' (by simp)
            have := hobj _ (List.mem_of_getElem? hm')
            exact ⟨r.1, refs', hw.1, by simp only [SObj.ref, mvObj] at hr0; rw [← hr0]; exact this⟩
          | mstruct g fs =>
            obtain ⟨r', vs', s', n', ho', _⟩ := SObj.cellAs_eq h1
            have hm' := get_of_getD ho' (by simp)
            have hH := hobj _ (List.mem_of_getElem? hm')
            have hc := SObj.cellAs_holds hH (ho' ▸ h1)
            rw [ho'] at hr0
            simp only [SObj.ref, mvObj] at hr0 hc
            rw [hw.1, ← hr0]
            exact hc
          | _ => cases ho
      · cases hc

end SS

end Vjl.Logic
