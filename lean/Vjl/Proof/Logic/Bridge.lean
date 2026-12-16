/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound

namespace Vjl.Logic

theorem Correct.weaken {P : Program} {f : Nat} {s s' : FnSpec} (H : Correct P f s)
    (hpre : ∀ args h, s'.pre args h → s.pre args h)
    (hpost : ∀ args h v h', s'.pre args h → s.post args h v h' → s'.post args h v h') :
    Correct P f s' := by
  intro args h hp o
  obtain ⟨fuel, H⟩ := H args h (hpre args h hp) o
  refine ⟨fuel, ?_⟩
  rcases H with ⟨v, h', hrun, hq⟩ | hx
  · exact .inl ⟨v, h', hrun, hpost args h v h' hp hq⟩
  · exact .inr hx

theorem LibSpec.weaken {p : Library} {s s' : FnSpec} (H : LibSpec p s)
    (hpre : ∀ args h, s'.pre args h → s.pre args h)
    (hpost : ∀ args h v h', s'.pre args h → s.post args h v h' → s'.post args h v h') :
    LibSpec p s' := by
  intro o args h hp
  obtain ⟨v, h', hrun, hq⟩ := H o args h (hpre args h hp)
  exact ⟨v, h', hrun, hpost args h v h' hp hq⟩

theorem LibsOk.nil (ext : List Library) : LibsOk [] ext := fun _ _ _ h => by simp at h

theorem LibsOk.cons {s : TSpec} {libs : List TSpec} {e : Library} {ext : List Library}
    (h : LibSpec e s.toFnSpec) (H : LibsOk libs ext) : LibsOk (s :: libs) (e :: ext) := by
  intro o k s' hk
  cases k with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    exact h o
  | succ k =>
    simp only [List.getElem?_cons_succ] at hk
    have := H o k s' hk
    simpa [List.getD_eq_getElem?_getD] using this

def TSpec.unknown : TSpec where
  name := "unknown"
  sig := { params := [], names := [], ret := .raw }
  pre := fun _ => False
  post := fun _ _ _ => True

theorem LibSpec.unknown (p : Library) : LibSpec p TSpec.unknown.toFnSpec := by
  intro _ args h hp
  obtain ⟨_, _, hf⟩ := hp
  exact hf.elim

theorem cutsVC.of_get {R : RProg} {A : TAnnot} {f : Nat} {s : TSpec} {fn : RFn} :
    ∀ (l : List (Nat × TCut s.sig)),
      (∀ i, match get? l i with
        | some (pc, c) => Seg c.name (cutVC R A f s fn pc c)
        | none => True) → cutsVC R A f s fn l
  | [], _ => trivial
  | _ :: rest, h => ⟨h 0, cutsVC.of_get rest fun i => h (i + 1)⟩

def AllSVC (R : RProg) (A : TAnnot) : List (Option TSpec) → Nat → Prop
  | [], _ => True
  | none :: rest, i => AllSVC R A rest (i + 1)
  | some _ :: rest, i => SVC R A i ∧ AllSVC R A rest (i + 1)

theorem AllSVC.get {R : RProg} {A : TAnnot} : ∀ (l : List (Option TSpec)) (i : Nat),
    AllSVC R A l i → ∀ k s, l[k]? = some (some s) → SVC R A (i + k)
  | [], _, _, _, _, h => by simp at h
  | x :: xs, i, H, k, s, h => by
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact H.1
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      have H' : AllSVC R A xs (i + 1) := by
        cases x with
        | none => exact H
        | some _ => exact H.2
      have := AllSVC.get xs (i + 1) H' k s h
      rwa [Nat.add_assoc, Nat.add_comm 1 k] at this

theorem TAnnot.sound {P : Program} {A : TAnnot}
    (H : ∀ f s, A.spec f = some s → VC P A.toAnnot f s.toFnSpec) :
    ∀ f s, A.spec f = some s → Correct P f s.toFnSpec := by
  have K := Vjl.sound (P := P) (A := A.toAnnot) fun f s' hs' => by
    unfold Annot.spec TAnnot.toAnnot at hs'
    simp only [List.getElem?_map] at hs'
    cases e : A.specs[f]? with
    | none => rw [e] at hs'; cases hs'
    | some o =>
      rw [e] at hs'
      cases o with
      | none => cases hs'
      | some s =>
        cases hs'
        exact H f s (by simp [TAnnot.spec, e])
  intro f s hs
  apply K
  unfold TAnnot.spec at hs
  unfold Annot.spec TAnnot.toAnnot
  simp only [List.getElem?_map]
  cases e : A.specs[f]? with
  | none => rw [e] at hs; cases hs
  | some o =>
    rw [e] at hs
    cases o with
    | none => cases hs
    | some s' => cases hs; rfl

theorem TAnnot.correct {P : Program} {ext : List Library} {R : RProg} {A : TAnnot}
    (hR : R.Denotes ext P) (hL : LibsOk A.libs ext) (H : AllSVC R A A.specs 0) :
    ∀ f s, A.spec f = some s → Correct P f s.toFnSpec := by
  refine TAnnot.sound fun f s hs => SVC.sound hR hL ?_ s hs
  have h : A.specs[f]? = some (some s) := by
    unfold TAnnot.spec at hs
    cases e : A.specs[f]? with
    | none => rw [e] at hs; cases hs
    | some o => rw [e] at hs; cases o with
      | none => cases hs
      | some s' => cases hs; rfl
  simpa using AllSVC.get A.specs 0 H f s h

end Vjl.Logic
