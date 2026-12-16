/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.WP

namespace Vjl

def Good (Q : Value → Heap → Prop) (E : Heap → Prop) (X : Bool → Heap → Prop) : Res → Prop
  | .ok v h => Q v h
  | .exc _ h => E h
  | .exhausted r h => X r h
  | .err => False
  | .timeout => False

theorem Good.ne {Q : Value → Heap → Prop} {E : Heap → Prop} {X : Bool → Heap → Prop} :
    ∀ {r : Res}, Good Q E X r → r ≠ .timeout
  | .ok .., _ | .exc .., _ | .exhausted .., _ | .err, _ => by simp
  | .timeout, h => h.elim

theorem resume_congr {r : Bool} {hs : List Nat} {h : Heap} {F G : Nat → List Nat → Res}
    (hFG : ∀ c hs', F c hs' ≠ .timeout → G c hs' = F c hs') (hne : resume r hs h F ≠ .timeout) :
    resume r hs h G = resume r hs h F := by
  cases r <;> cases hs <;> simp only [resume] at hne ⊢
  exact hFG _ _ hne

theorem run_succ {P : Program} : ∀ {n o f pc hs env h},
    run P o n f pc hs env h ≠ .timeout → run P o (n + 1) f pc hs env h = run P o n f pc hs env h := by
  intro n
  induction n with
  | zero => intro o f pc hs env h H; simp [run] at H
  | succ n ih =>
    intro o f pc hs env h H
    have R : ∀ {o' : Oracle} {f' : Nat} {env' : Env} {h' : Heap} {r : Bool} {hs' : List Nat},
        resume r hs' h' (fun c hs'' => run P o' n f' c hs'' env' h') ≠ .timeout →
        resume r hs' h' (fun c hs'' => run P o' (n + 1) f' c hs'' env' h') =
          resume r hs' h' (fun c hs'' => run P o' n f' c hs'' env' h') :=
      fun hne => resume_congr (fun _ _ hc => ih hc) hne
    unfold run at H ⊢
    cases hst : P.stmt f pc with
    | none => rfl
    | some s =>
      rw [hst] at H
      cases s with
      | set d r =>
        cases r with
        | arg a =>
          simp only at H ⊢
          by_cases ho : o.now = true
          · simp only [ite_eq_left ho] at H ⊢; exact R H
          · simp only [ite_eq_right ho] at H ⊢
            cases ha : env.arg a with
            | none => rfl
            | some v => simp only [ha] at H ⊢; exact ih H
        | prim p as =>
          simp only at H ⊢
          cases hv : env.args as with
          | none => rfl
          | some vs =>
            simp only [hv] at H ⊢
            cases hr : p.run (P.externalsAt o) vs h with
            | ok v h' =>
              simp only [hr] at H ⊢
              by_cases hc : (o.now && p.mayExhaust) = true
              · simp only [ite_eq_left hc] at H ⊢; exact R H
              · simp only [ite_eq_right hc] at H ⊢; exact ih H
            | exc kind h' =>
              simp only [hr] at H ⊢
              by_cases ho : o.now = true
              · simp only [ite_eq_left ho] at H ⊢; exact R H
              · simp only [ite_eq_right ho] at H ⊢
                cases hs with
                | nil => rfl
                | cons c hs' => exact ih H
            | unsupported => rfl
        | call g as =>
          simp only at H ⊢
          cases hv : env.args as with
          | none => rfl
          | some vs =>
            simp only [hv] at H ⊢
            by_cases ho : o.now = true
            · simp only [ite_eq_left ho] at H ⊢; exact R H
            · simp only [ite_eq_right ho] at H ⊢
              have e : ∀ x, run P o.inner n g 0 [] (P.entry g vs) h = x → x ≠ .timeout →
                  run P o.inner (n + 1) g 0 [] (P.entry g vs) h = x :=
                fun x hx hne => (ih (hx ▸ hne)).trans hx
              cases hc : run P o.inner n g 0 [] (P.entry g vs) h with
              | ok v h₁ =>
                rw [e _ hc (by simp)]; simp only [hc] at H ⊢; exact ih H
              | exc kind h₁ =>
                rw [e _ hc (by simp)]; simp only [hc] at H ⊢
                cases hs with
                | nil => rfl
                | cons c hs' => exact ih H
              | exhausted r h₁ =>
                rw [e _ hc (by simp)]; simp only [hc] at H ⊢; exact R H
              | err => rw [e _ hc (by simp)]
              | timeout => simp only [hc] at H; exact absurd rfl H
      | goto t => exact ih H
      | gotoIfNot c t =>
        simp only at H ⊢
        split at H
        · exact ih H
        · exact ih H
        · rfl
      | ret a =>
        simp only at H ⊢
        by_cases ho : o.now = true
        · simp only [ite_eq_left ho] at H ⊢; exact R H
        · simp only [ite_eq_right ho]
      | cut keep => exact ih H
      | throw kind =>
        simp only at H ⊢
        by_cases ho : o.now = true
        · simp only [ite_eq_left ho] at H ⊢; exact R H
        · simp only [ite_eq_right ho] at H ⊢
          cases hs with
          | nil => rfl
          | cons c hs' => exact ih H
      | rethrow a kind =>
        simp only at H ⊢
        cases ha : env.arg a with
        | none => rfl
        | some v =>
          rw [ha] at H
          simp only at H ⊢
          by_cases ho : (o.now || v.isExhaustion) = true
          · simp only [ite_eq_left ho] at H ⊢; exact R H
          · simp only [ite_eq_right ho] at H ⊢
            cases hs with
            | nil => rfl
            | cons c hs' => exact ih H
      | enter c => exact ih H
      | leave k => exact ih H
      | fail => rfl

theorem run_mono {P : Program} {o : Oracle} {n m f pc hs env h} (hle : n ≤ m)
    (H : run P o n f pc hs env h ≠ .timeout) : run P o m f pc hs env h = run P o n f pc hs env h := by
  induction hle with
  | refl => rfl
  | step _ ih => rw [run_succ (by rw [ih]; exact H), ih]

theorem Good.mono {P : Program} {o : Oracle} {n m f pc hs env h} {Q : Value → Heap → Prop}
    {E : Heap → Prop} {X : Bool → Heap → Prop} (hle : n ≤ m)
    (H : Good Q E X (run P o n f pc hs env h)) : Good Q E X (run P o m f pc hs env h) := by
  rw [run_mono hle H.ne]; exact H

theorem resume_mono {P : Program} {o : Oracle} {f : Nat} {env : Env} {h : Heap} {r : Bool}
    {hs : List Nat} {n m : Nat} {Q : Value → Heap → Prop} {E : Heap → Prop} {X : Bool → Heap → Prop}
    (hle : n ≤ m) (H : Good Q E X (resume r hs h fun c hs' => run P o n f c hs' env h)) :
    Good Q E X (resume r hs h fun c hs' => run P o m f c hs' env h) := by
  cases r <;> cases hs <;> try exact H
  exact Good.mono hle H

def quiet : Oracle := fun _ => false

def Stmt.rethrows : Stmt → Bool
  | .rethrow _ _ => true
  | _ => false

def Program.NoRethrow (P : Program) : Prop :=
  ∀ fn ∈ P.fns, ∀ s ∈ fn.code, s.rethrows = false

instance (P : Program) : Decidable P.NoRethrow :=
  inferInstanceAs (Decidable (∀ fn ∈ P.fns, ∀ s ∈ fn.code, s.rethrows = false))

theorem Program.NoRethrow.stmt {P : Program} (hP : P.NoRethrow) {f pc : Nat} {a : Arg} {k : String} :
    P.stmt f pc ≠ some (.rethrow a k) := by
  intro H
  unfold Program.stmt at H
  cases hf : P.fns[f]? with
  | none => simp [hf] at H
  | some fn =>
    simp only [hf] at H
    have := hP fn (List.mem_of_getElem? hf) _ (List.mem_of_getElem? H)
    simp [Stmt.rethrows] at this

theorem run_quiet {P : Program} (hP : P.NoRethrow) : ∀ {n f pc hs env h r h'},
    run P quiet n f pc hs env h ≠ .exhausted r h' := by
  intro n
  induction n with
  | zero => intro f pc hs env h r h' H; simp [run] at H
  | succ n ih =>
    intro f pc hs env h r h' H
    have hn : quiet.now = false := rfl
    have hx : quiet.next = quiet := rfl
    have hi : quiet.inner = quiet := rfl
    unfold run at H
    rw [hx, hi] at H
    cases hst : P.stmt f pc with
    | none => simp [hst] at H
    | some s =>
      rw [hst] at H
      cases s with
      | set d rhs =>
        cases rhs with
        | arg a =>
          simp only [hn, Bool.false_eq_true, ↓reduceIte] at H
          cases ha : env.arg a with
          | none => simp [ha] at H
          | some v => simp only [ha] at H; exact ih H
        | prim p as =>
          simp only at H
          cases hv : env.args as with
          | none => simp [hv] at H
          | some vs =>
            simp only [hv] at H
            cases hr : p.run (P.externalsAt quiet) vs h with
            | ok v h₁ => simp only [hr, hn, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at H; exact ih H
            | exc kind h₁ =>
              simp only [hr, hn, Bool.false_eq_true, ↓reduceIte] at H
              cases hs with
              | nil => simp at H
              | cons c hs' => exact ih H
            | unsupported => simp [hr] at H
        | call g as =>
          simp only at H
          cases hv : env.args as with
          | none => simp [hv] at H
          | some vs =>
            simp only [hv, hn, Bool.false_eq_true, ↓reduceIte] at H
            cases hc : run P quiet n g 0 [] (P.entry g vs) h with
            | ok v h₁ => simp only [hc] at H; exact ih H
            | exc kind h₁ =>
              simp only [hc] at H
              cases hs with
              | nil => simp at H
              | cons c hs' => exact ih H
            | exhausted r₁ h₁ => exact ih hc
            | err => simp [hc] at H
            | timeout => simp [hc] at H
      | goto t => exact ih H
      | gotoIfNot c t =>
        simp only at H
        split at H
        · exact ih H
        · exact ih H
        · simp at H
      | ret a =>
        simp only [hn, Bool.false_eq_true, ↓reduceIte] at H
        split at H <;> simp at H
      | cut keep => exact ih H
      | throw kind =>
        simp only [hn, Bool.false_eq_true, ↓reduceIte] at H
        cases hs with
        | nil => simp at H
        | cons c hs' => exact ih H
      | rethrow a kind => exact absurd hst hP.stmt
      | enter c => exact ih H
      | leave k => exact ih H
      | fail => simp at H

def Stmt.guards : Stmt → Bool
  | .enter _ => true
  | _ => false

def Program.Unguarded (P : Program) : Prop :=
  ∀ fn ∈ P.fns, ∀ s ∈ fn.code, s.guards = false

instance (P : Program) : Decidable P.Unguarded :=
  inferInstanceAs (Decidable (∀ fn ∈ P.fns, ∀ s ∈ fn.code, s.guards = false))

theorem Program.Unguarded.stmt {P : Program} (hP : P.Unguarded) {f pc c : Nat} :
    P.stmt f pc ≠ some (.enter c) := by
  intro H
  unfold Program.stmt at H
  cases hf : P.fns[f]? with
  | none => simp [hf] at H
  | some fn =>
    simp only [hf] at H
    have := hP fn (List.mem_of_getElem? hf) _ (List.mem_of_getElem? H)
    simp [Stmt.guards] at this

def Program.Deterministic (P : Program) : Prop := ∀ e ∈ P.externals, _root_.Vjl.Deterministic e

theorem Program.Deterministic.of_nil {P : Program} (h : P.externals = []) : P.Deterministic := by
  intro e m
  rw [h] at m
  cases m

theorem run_unguarded {P : Program} (hP : P.Unguarded) (hD : P.Deterministic) : ∀ {n o f pc env h},
    run P o n f pc [] env h = run P quiet n f pc [] env h ∨
      ∃ r h', run P o n f pc [] env h = .exhausted r h' := by
  intro n
  induction n with
  | zero => intro o f pc env h; left; rfl
  | succ n ih =>
    intro o f pc env h
    have hn : quiet.now = false := rfl
    have hx : quiet.next = quiet := rfl
    have hi : quiet.inner = quiet := rfl
    have stop : ∀ r h' (k : Nat → List Nat → Res), ∃ r' h'', resume r [] h' k = .exhausted r' h'' :=
      fun r h' k => ⟨r, h', by cases r <;> rfl⟩
    unfold run
    rw [hx, hi]
    cases hst : P.stmt f pc with
    | none => left; rfl
    | some s =>
      cases s with
      | set d rhs =>
        cases rhs with
        | arg a =>
          cases ho : o.now
          · simp only [hn, Bool.false_eq_true, ↓reduceIte]
            cases env.arg a with
            | none => left; rfl
            | some v => exact ih
          · right; simp only [↓reduceIte]; exact stop _ _ _
        | prim p as =>
          simp only
          cases env.args as with
          | none => left; rfl
          | some vs =>
            simp only
            rw [show P.externalsAt o = P.externalsAt quiet from
              List.map_congr_left fun e m => hD e m o quiet]
            cases p.run (P.externalsAt quiet) vs h with
            | ok v h₁ =>
              simp only [hn, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              cases ho : o.now
              · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact ih
              · cases hm : p.mayExhaust
                · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact ih
                · right; simp only [Bool.and_self, ↓reduceIte]; exact stop _ _ _
            | exc kind h₁ =>
              simp only [hn, Bool.false_eq_true, ↓reduceIte]
              cases ho : o.now
              · left; rfl
              · right; simp only [↓reduceIte]; exact stop _ _ _
            | unsupported => left; rfl
        | call g as =>
          simp only
          cases env.args as with
          | none => left; rfl
          | some vs =>
            simp only [hn, Bool.false_eq_true, ↓reduceIte]
            cases ho : o.now
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rcases @ih o.inner g 0 (P.entry g vs) h with he | ⟨r, h₁, he⟩
              · rw [he]
                cases run P quiet n g 0 [] (P.entry g vs) h with
                | ok v h₁ => exact ih
                | exc kind h₁ => left; rfl
                | exhausted r h₁ => right; exact stop r h₁ _
                | err => left; rfl
                | timeout => left; rfl
              · right; rw [he]; exact stop _ _ _
            · right; simp only [↓reduceIte]; exact stop _ _ _
      | goto t => exact ih
      | gotoIfNot c t =>
        simp only
        split
        · exact ih
        · exact ih
        · left; rfl
      | ret a =>
        simp only [hn, Bool.false_eq_true, ↓reduceIte]
        cases ho : o.now
        · left; rfl
        · right; simp only [↓reduceIte]; exact stop _ _ _
      | cut keep => exact ih
      | throw kind =>
        simp only [hn, Bool.false_eq_true, ↓reduceIte]
        cases ho : o.now
        · left; rfl
        · right; simp only [↓reduceIte]; exact stop _ _ _
      | rethrow a kind =>
        simp only
        cases env.arg a with
        | none => left; rfl
        | some v =>
          simp only [hn, Bool.false_or]
          cases hx : v.isExhaustion
          · cases ho : o.now
            · left; rfl
            · right; simp only [Bool.true_or, ↓reduceIte]; exact stop _ _ _
          · right; simp only [Bool.or_true, ↓reduceIte]; exact stop _ _ _
      | enter c => exact absurd hst hP.stmt
      | leave k => simp only [List.drop_nil]; exact ih
      | fail => left; rfl

theorem call_unguarded {P : Program} (hP : P.Unguarded) (hD : P.Deterministic) {n f args h v h'}
    (H : call P quiet n f args h = .ok v h') (o : Oracle) :
    call P o n f args h = .ok v h' ∨ ∃ r h'', call P o n f args h = .exhausted r h'' := by
  unfold call at H ⊢
  rcases run_unguarded hP hD (n := n) (o := o) (f := f) (pc := 0) (env := P.entry f args) (h := h) with
    e | e
  · exact .inl (e.trans H)
  · exact .inr e

def Realises (P : Program) (f pc : Nat) (hs : List Nat) (env : Env) (h : Heap)
    (Q : Value → Heap → Prop) (E : Heap → Prop) (X : Bool → Heap → Prop) : Prop :=
  ∀ o, ∃ m, Good Q E X (run P o m f pc hs env h)

private theorem step_good {P : Program} {o : Oracle} {f pc hs env h f' pc' hs' env' h'}
    {Q : Value → Heap → Prop} {E : Heap → Prop} {X : Bool → Heap → Prop}
    (hstep : ∀ m, run P o (m + 1) f pc hs env h = run P o.next m f' pc' hs' env' h')
    (H : Realises P f' pc' hs' env' h' Q E X) : ∃ m, Good Q E X (run P o m f pc hs env h) := by
  obtain ⟨m, hm⟩ := H o.next
  exact ⟨m + 1, by rw [hstep]; exact hm⟩

private theorem resume_good {P : Program} {o : Oracle} {f : Nat} {env : Env} {h : Heap} {r : Bool}
    {hs : List Nat} {Q : Value → Heap → Prop} {E : Heap → Prop} {X : Bool → Heap → Prop}
    {K : Nat → List Nat → Prop}
    (H : wpRes r hs h K X) (ih : ∀ c hs', K c hs' → Realises P f c hs' env h Q E X) :
    ∃ m, Good Q E X (resume r hs h fun c hs' => run P o m f c hs' env h) := by
  cases r <;> cases hs <;> simp only [wpRes] at H
  · exact ⟨0, H⟩
  · exact ⟨0, H⟩
  · exact ih _ _ H o

theorem wp_sound {P : Program} {A : Annot} {T : Top} {Q₀ : Value → Heap → Prop}
    {E₀ : Heap → Prop} {X₀ : Bool → Heap → Prop} {bound : Option Measure}
    (HC : ∀ g s vs h μ, A.spec g = some s → s.pre vs h → s.variant vs h μ → CallLt A T g μ →
      ∀ o, ∃ m, Good (s.post vs h) (fun _ => False) (fun _ _ => True) (run P o m g 0 [] (P.entry g vs) h))
    (HK : ∀ pc c env h μ, A.cut T.f pc = some c → c.inv T.args T.h env h →
      c.measure T.args T.h env h μ → (∀ b, bound = some b → Measure.Lt μ b) →
      Realises P T.f (pc + 1) c.handlers env h Q₀ E₀ X₀) :
    ∀ n f pc inl hs env h Q E X, (inl = false → f = T.f ∧ Q = Q₀ ∧ E = E₀ ∧ X = X₀) →
      wp P A T n f pc inl bound hs env h Q E X → Realises P f pc hs env h Q E X := by
  intro n
  induction n with
  | zero => intro f pc inl hs env h Q E X _ H; simp [wp] at H
  | succ n ih =>
    intro f pc inl hs env h Q E X htop H o
    have back : ∀ {pc' hs' env' h'}, wp P A T n f pc' inl bound hs' env' h' Q E X →
        Realises P f pc' hs' env' h' Q E X :=
      fun H' => ih _ _ _ _ _ _ _ _ _ htop H'
    unfold wp at H
    split at H <;> rename_i hs'
    · exact H.elim
    · obtain ⟨HR, v, ha, H⟩ := H
      by_cases ho : o.now = true
      · obtain ⟨m, hm⟩ := resume_good (o := o.next) HR fun _ _ Hc => back Hc
        exact ⟨m + 1, by simp only [run, hs']; rw [ite_eq_left ho]; exact hm⟩
      · exact step_good (fun m => by simp only [run, hs']; rw [ite_eq_right ho]; simp only [ha]) (back H)
    · rename_i d p as
      obtain ⟨vs, ha, H⟩ := H
      obtain ⟨v, h₁, hp, H, HR⟩ := H o
      have hrun : p.run (P.externalsAt o) vs h = .ok v h₁ := by simp [PrimTag.run, hp]
      by_cases hc : (o.now && p.mayExhaust) = true
      · have hm : p.mayExhaust = true := by
          revert hc; cases o.now <;> cases p.mayExhaust <;> simp
        obtain ⟨m, hg⟩ := resume_good (o := o.next) (HR hm) fun _ _ Hc => back Hc
        exact ⟨m + 1, by simp only [run, hs', ha, hrun]; rw [ite_eq_left hc]; exact hg⟩
      · exact step_good (fun m => by simp only [run, hs', ha, hrun]; rw [ite_eq_right hc]) (back H)
    · rename_i d g as
      obtain ⟨vs, ha, HR, H⟩ := H
      by_cases ho : o.now = true
      · obtain ⟨m, hm⟩ := resume_good (o := o.next) HR fun _ _ Hc => back Hc
        exact ⟨m + 1, by simp only [run, hs', ha]; rw [ite_eq_left ho]; exact hm⟩
      · have cont : ∀ m₁ (x : Res), run P o.inner m₁ g 0 [] (P.entry g vs) h = x → x ≠ .timeout →
            ∀ m₂, Good Q E X (match x with
              | .ok v h' => run P o.next m₂ f (pc + 1) hs (env.set d v) h'
              | .exc kind h' =>
                match hs with
                | c :: hs' => run P o.next m₂ f c hs' env h'
                | [] => .exc kind h'
              | .exhausted r h' => resume r hs h' fun c hs' => run P o.next m₂ f c hs' env h'
              | r => r) → ∃ m, Good Q E X (run P o m f pc hs env h) := by
          intro m₁ x hx hne m₂ hg
          refine ⟨max m₁ m₂ + 1, ?_⟩
          simp only [run, hs', ha]
          rw [ite_eq_right ho, run_mono (Nat.le_max_left m₁ m₂) (by rw [hx]; exact hne), hx]
          cases x with
          | ok v h' => exact Good.mono (Nat.le_max_right m₁ m₂) hg
          | exc kind h' =>
            cases hs with
            | nil => exact hg
            | cons c hs' => exact Good.mono (Nat.le_max_right m₁ m₂) hg
          | exhausted r h' => exact resume_mono (Nat.le_max_right m₁ m₂) hg
          | err => exact hg
          | timeout => exact hg
        split at H <;> rename_i hg
        · obtain ⟨hpre, ⟨μ, hvar⟩, hlt, Hpost, Hexh⟩ := H
          obtain ⟨m₁, hm₁⟩ := HC _ _ _ _ _ hg hpre hvar (hlt μ hvar) o.inner
          generalize hr : run P o.inner m₁ g 0 [] (P.entry g vs) h = x at hm₁
          cases x with
          | ok v₁ h₁ =>
            obtain ⟨m₂, hm₂⟩ := back (Hpost _ _ hm₁) o.next
            exact cont m₁ _ hr (by simp) m₂ hm₂
          | exhausted r h₁ =>
            obtain ⟨m₂, hm₂⟩ := resume_good (o := o.next) (Hexh r h₁) fun _ _ Hc => back Hc
            exact cont m₁ _ hr (by simp) m₂ hm₂
          | exc _ _ => exact (show False from hm₁).elim
          | err => exact (show False from hm₁).elim
          | timeout => exact (show False from hm₁).elim
        · obtain ⟨m₁, hm₁⟩ := ih _ _ _ _ _ _ _ _ _ (by simp) H o.inner
          generalize hr : run P o.inner m₁ g 0 [] (P.entry g vs) h = x at hm₁
          cases x with
          | ok v₁ h₁ =>
            obtain ⟨m₂, hm₂⟩ := back hm₁ o.next
            exact cont m₁ _ hr (by simp) m₂ hm₂
          | exc kind h₁ =>
            cases hs with
            | nil => exact cont m₁ _ hr (by simp) 0 hm₁
            | cons c rest =>
              obtain ⟨m₂, hm₂⟩ := back hm₁ o.next
              exact cont m₁ _ hr (by simp) m₂ hm₂
          | exhausted r h₁ =>
            obtain ⟨m₂, hm₂⟩ := resume_good (o := o.next) hm₁ fun _ _ Hc => back Hc
            exact cont m₁ _ hr (by simp) m₂ hm₂
          | err => exact (show False from hm₁).elim
          | timeout => exact (show False from hm₁).elim
    · exact step_good (fun m => by simp [run, hs']) (back H)
    · obtain ⟨b, ha, H⟩ := H
      cases b with
      | true =>
        rw [ite_eq_left rfl] at H
        exact step_good (fun m => by simp [run, hs', ha]) (back H)
      | false =>
        rw [ite_eq_right (by simp)] at H
        exact step_good (fun m => by simp [run, hs', ha]) (back H)
    · obtain ⟨HR, v, ha, hq⟩ := H
      by_cases ho : o.now = true
      · obtain ⟨m, hm⟩ := resume_good (o := o.next) HR fun _ _ Hc => back Hc
        exact ⟨m + 1, by simp only [run, hs']; rw [ite_eq_left ho]; exact hm⟩
      · exact ⟨1, by simp only [run, hs']; rw [ite_eq_right ho]; simp only [ha]; exact hq⟩
    · split at H <;> rename_i hc
      · obtain ⟨hinl, hhs, hinv, ⟨μ, hμ⟩, hb⟩ := H
        obtain ⟨rfl, rfl, rfl, rfl⟩ := htop hinl
        subst hhs
        exact step_good (fun m => by simp [run, hs'])
          (HK _ _ _ _ _ hc hinv hμ (fun b hbd => hb μ b hμ hbd))
      · exact step_good (fun m => by simp [run, hs']) (back H)
    · rename_i kind
      obtain ⟨HR, H⟩ := H
      by_cases ho : o.now = true
      · obtain ⟨m, hm⟩ := resume_good (o := o.next) HR fun _ _ Hc => back Hc
        exact ⟨m + 1, by simp only [run, hs']; rw [ite_eq_left ho]; exact hm⟩
      · cases hs with
        | nil => exact ⟨1, by simp only [run, hs']; rw [ite_eq_right ho]; exact H⟩
        | cons c rest =>
          exact step_good (fun m => by simp only [run, hs']; rw [ite_eq_right ho]) (back H)
    · rename_i a kind
      obtain ⟨v, ha, HR, H⟩ := H
      by_cases ho : (o.now || v.isExhaustion) = true
      · obtain ⟨m, hm⟩ := resume_good (o := o.next) HR fun _ _ Hc => back Hc
        exact ⟨m + 1, by simp only [run, hs', ha]; rw [ite_eq_left ho]; exact hm⟩
      · have hx : v.isExhaustion = false := by
          cases hv : v.isExhaustion <;> simp_all
        have H := H hx
        cases hs with
        | nil => exact ⟨1, by simp only [run, hs', ha]; rw [ite_eq_right ho]; exact H⟩
        | cons c rest =>
          exact step_good (fun m => by simp only [run, hs', ha]; rw [ite_eq_right ho]) (back H)
    · exact step_good (fun m => by simp [run, hs']) (back H)
    · exact step_good (fun m => by simp [run, hs']) (back H)
    · exact H.elim

theorem mem_of_lookup {α : Type u} {β : Type v} [BEq α] [LawfulBEq α] {l : List (α × β)} {k : α} {v : β}
    (h : l.lookup k = some v) : (k, v) ∈ l := by
  obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp h
  simp

theorem sound {P : Program} {A : Annot}
    (H : ∀ f s, A.spec f = some s → VC P A f s) :
    ∀ f s, A.spec f = some s → Correct P f s := by
  have wfLex := (Prod.lex ⟨_, Nat.lt_wfRel.wf⟩ ⟨_, Measure.wf⟩).wf
  suffices key : ∀ (p : Nat × Measure) f s, A.spec f = some s → ∀ args h, s.pre args h →
      s.variant args h p.2 → p.1 = A.rank f →
      ∀ o, ∃ m, Good (s.post args h) (fun _ => False) (fun _ _ => True) (run P o m f 0 [] (P.entry f args) h) by
    intro f s hs args h hpre o
    obtain ⟨μ, hvar⟩ := (H f s hs).1 args h hpre
    obtain ⟨m, hm⟩ := key (A.rank f, μ) f s hs args h hpre hvar rfl o
    refine ⟨m, ?_⟩
    unfold call
    generalize run P o m f 0 [] (P.entry f args) h = x at hm
    cases x with
    | ok v h' => exact .inl ⟨v, h', rfl, hm⟩
    | exhausted r h' => exact .inr ⟨r, h', rfl⟩
    | exc _ _ => exact hm.elim
    | err => exact hm.elim
    | timeout => exact hm.elim
  intro p
  induction p using wfLex.induction with
  | _ p ihp =>
    obtain ⟨r₀, μ₀⟩ := p
    intro f s hs args h₀ hpre hvar hrank
    subst hrank
    obtain ⟨_, hentry, hcuts⟩ := H f s hs
    let T : Top := ⟨f, args, h₀, A.rank f, μ₀⟩
    have HC : ∀ g sg vs h μ, A.spec g = some sg → sg.pre vs h → sg.variant vs h μ →
        CallLt A T g μ →
        ∀ o, ∃ m, Good (sg.post vs h) (fun _ => False) (fun _ _ => True) (run P o m g 0 [] (P.entry g vs) h) := by
      intro g sg vs h μ hg hgpre hgvar hlt
      refine ihp (A.rank g, μ) ?_ g sg hg vs h hgpre hgvar rfl
      rcases hlt with hlt | ⟨heq, hlt⟩
      · exact Prod.Lex.left _ _ hlt
      · show Prod.Lex _ _ (A.rank g, _) (A.rank f, _)
        rw [heq]
        exact Prod.Lex.right _ hlt
    have HB : ∀ (μ : Measure) pc c env h, A.cut f pc = some c → c.inv args h₀ env h →
        c.measure args h₀ env h μ →
        Realises P f (pc + 1) c.handlers env h (s.post args h₀) (fun _ => False) (fun _ _ => True) := by
      intro μ
      induction μ using Measure.wf.induction with
      | _ μ ihμ =>
        intro pc c env h hc hinv hμ
        refine wp_sound (T := T) (bound := some μ) HC ?_ _ _ _ _ _ _ _ _ _ _
          (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
          (hcuts pc c (mem_of_lookup hc) args h₀ μ₀ hpre hvar env h μ hinv hμ)
        intro pc' c' env' h' μ' hc' hinv' hμ' hlt
        exact ihμ μ' (hlt _ rfl) pc' c' env' h' hc' hinv' hμ'
    exact wp_sound (T := T) (bound := none) HC
      (fun pc c env h μ hc hinv hμ _ => HB μ pc c env h hc hinv hμ) _ _ _ _ _ _ _ _ _ _
      (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (hentry args h₀ μ₀ hpre hvar)

end Vjl
