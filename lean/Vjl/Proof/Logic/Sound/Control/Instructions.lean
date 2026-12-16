/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Control.StateExtension

namespace Vjl.Logic

namespace SS

theorem drop_cons {α : Type u} : ∀ {pc : Nat} {l : List α} {s : α} {rest : List α},
    l.drop pc = s :: rest → l[pc]? = some s ∧ rest = l.drop (pc + 1)
  | 0, x :: xs, s, rest, h => by simp at h; obtain ⟨rfl, rfl⟩ := h; simp
  | pc + 1, x :: xs, s, rest, h => by
    simp only [List.drop_succ_cons] at h
    have := drop_cons (pc := pc) (l := xs) h
    simpa using this
  | 0, [], _, _, h => by simp at h
  | _ + 1, [], _, _, h => by simp at h

theorem fns_get {ext : List Library} {R : RProg} {P : Program} (hR : R.denote ext = P) {f : Nat} {fn : RFn}
    (hf : get? R.fns f = some fn) : P.fns[f]? = some fn.toFn := by
  subst hR
  rw [get?] at hf
  simp [RProg.denote, hf]

theorem stmt_of_code {ext : List Library} {R : RProg} {P : Program} (hR : R.denote ext = P) {f : Nat}
    {fn : RFn} (hf : get? R.fns f = some fn) {pc : Nat} {s : Stmt} {rest : List Stmt}
    (hc : drop pc fn.code = s :: rest) :
    P.stmt f pc = some s ∧ rest = drop (pc + 1) fn.code ∧ s ∈ fn.code := by
  rw [drop] at hc
  obtain ⟨h1, h2⟩ := drop_cons hc
  refine ⟨?_, by rw [drop]; exact h2, List.mem_of_getElem? h1⟩
  simp [Program.stmt, fns_get hR hf, RFn.toFn, h1]

theorem wf_of {R : RProg} (hw : R.wfB = true) {f : Nat} {fn : RFn} (hf : get? R.fns f = some fn)
    {s : Stmt} (hs : s ∈ fn.code) : Stmt.wfB fn.nvars s = true := by
  rw [get?] at hf
  have h1 : fn ∈ R.fns := List.mem_of_getElem? hf
  unfold RProg.wfB at hw
  have h2 := List.all_eq_true.1 hw fn h1
  unfold RFn.wfB at h2
  exact List.all_eq_true.1 h2 s hs

theorem entry_eq {ext : List Library} {R : RProg} {P : Program} (hR : R.denote ext = P) {g : Nat} {fn : RFn}
    (hf : get? R.fns g = some fn) (ws : List Value) : P.entry g ws = Env.init fn.nvars ws := by
  simp [Program.entry, fns_get hR hf, RFn.toFn]

theorem spec_toAnnot (A : TAnnot) (g : Nat) : A.toAnnot.spec g = (specOf A g).map TSpec.toFnSpec := by
  simp only [Annot.spec, TAnnot.toAnnot, specOf, get?, List.getElem?_map]
  cases A.specs[g]? with
  | none => rfl
  | some o => cases o <;> rfl

theorem cutsOf_toAnnot {A : TAnnot} {f : Nat} {s : TSpec} (hs : specOf A f = some s) :
    A.toAnnot.cutsOf f = s.cuts.map fun pc => (pc.1, pc.2.toCut) := by
  simp only [Annot.cutsOf, TAnnot.toAnnot, List.getD_eq_getElem?_getD, List.getElem?_map]
  simp only [specOf, get?] at hs
  revert hs
  cases A.specs[f]? with
  | none => intro hs; cases hs
  | some o => cases o with
    | none => intro hs; cases hs
    | some s' => intro hs; cases hs; rfl

theorem cutsOf_none {A : TAnnot} {f : Nat} (hs : specOf A f = none) : A.toAnnot.cutsOf f = [] := by
  simp only [Annot.cutsOf, TAnnot.toAnnot, List.getD_eq_getElem?_getD, List.getElem?_map]
  simp only [specOf, get?] at hs
  revert hs
  cases A.specs[f]? with
  | none => intro; rfl
  | some o => cases o with
    | none => intro; rfl
    | some s' => intro hs; cases hs

theorem lookup_map {σ : Sig} (pc : Nat) : ∀ (l : List (Nat × TCut σ)),
    (l.map fun pc => (pc.1, pc.2.toCut)).lookup pc = (lookupCut pc l).map TCut.toCut
  | [] => rfl
  | (p, c) :: rest => by
    simp only [List.map_cons, List.lookup_cons, lookupCut]
    by_cases e : pc = p
    · subst e; simp [Nat.beq_refl]
    · have h1 : (pc == p) = false := by simp [e]
      rw [h1, beq_false_of_ne e]
      exact lookup_map pc rest

theorem cut_toAnnot {A : TAnnot} {f : Nat} {s : TSpec} (hs : specOf A f = some s) (pc : Nat) :
    A.toAnnot.cut f pc = (lookupCut pc s.cuts).map TCut.toCut := by
  simp only [Annot.cut, cutsOf_toAnnot hs, lookup_map]

theorem cut_none {A : TAnnot} {f : Nat} (hs : specOf A f = none) (pc : Nat) : A.toAnnot.cut f pc = none := by
  simp only [Annot.cut, cutsOf_none hs]; rfl

theorem rank_toAnnot (A : TAnnot) (g : Nat) : A.toAnnot.rank g = rankOf A g := by
  simp [Annot.rank, TAnnot.toAnnot, rankOf, getD_eq, List.getD_eq_getElem?_getD]

theorem All_callLt {C : Ctx} {g : Nat} {sg : TSpec} {m : Measure} {P : St → Prop} {o : Out}
    (h : Out.All P o) : Out.All P (callLt C g sg m o) := by
  unfold callLt
  split
  · exact h
  · split <;> exact h

theorem run_callLt {C : Ctx} {T : Top} {A' : Annot} {g : Nat} {sg : TSpec} {m : Measure} {o : Out}
    {K : SVal → St → Prop} (hT : T.rank = rankOf C.A C.f) (hμ : T.measure = C.μ)
    (hA : ∀ g, A'.rank g = rankOf C.A g) (h : (callLt C g sg m o).run K) : CallLt A' T g m ∧ o.run K := by
  unfold callLt at h
  unfold CallLt
  rw [hT, hμ, hA]
  split at h
  · rename_i hb
    exact ⟨Or.inl (Nat.le_of_ble_eq_true hb), h⟩
  · split at h
    · rename_i _ hb
      exact ⟨Or.inr ⟨beq_true_iff.1 hb, h.1⟩, h.2⟩
    · exact h.1.elim

end SS

end Vjl.Logic
