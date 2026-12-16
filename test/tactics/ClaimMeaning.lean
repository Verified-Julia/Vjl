/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Library
import Vjl.Proof.Sound

open Vjl

namespace ClaimMeaning

private theorem implementation (spec : FnSpec)
    (realizable : ∀ args heap, spec.pre args heap → ∃ v after, spec.post args heap v after) :
    ∃ external, LibSpec external spec ∧ Deterministic external := by
  classical
  have outcome (args heap) (admitted : spec.pre args heap) :
      ∃ result : Value × Heap, spec.post args heap result.1 result.2 := by
    obtain ⟨v, after, holds⟩ := realizable args heap admitted
    exact ⟨(v, after), holds⟩
  let external : Library := fun _ args heap =>
    if admitted : spec.pre args heap then
      let result := (outcome args heap admitted).choose
      .ok result.1 result.2
    else .unsupported
  refine ⟨external, fun _ args heap admitted => ?_, fun _ _ => rfl⟩
  let result := (outcome args heap admitted).choose
  exact ⟨result.1, result.2, by simp only [external, dif_pos admitted, result],
    (outcome args heap admitted).choose_spec⟩

theorem accepted_program_has_execution (accepted : Library.Claims) :
    ∃ e₀ e₁ args heap fuel result after,
      LibSpec e₀ Library.lib_isqrt__i64.spec ∧ LibSpec e₁ Library.lib_push_bang__vec_i64__i64.spec ∧
      Library.root_floor.spec.pre args heap ∧
      call (Library.prog e₀ e₁) quiet fuel Library.root_floor.id args heap = .ok result after ∧
      Library.root_floor.spec.post args heap result after := by
  obtain ⟨correct, witness, first, second⟩ := accepted
  obtain ⟨e₀, lib₀, det₀⟩ := implementation Library.lib_isqrt__i64.spec first
  obtain ⟨e₁, lib₁, det₁⟩ := implementation Library.lib_push_bang__vec_i64__i64.spec second
  obtain ⟨args, heap, admitted⟩ := witness
  obtain ⟨fuel, outcome⟩ := correct e₀ e₁ lib₀ det₀ lib₁ det₁ args heap admitted quiet
  rcases outcome with ⟨result, after, returns, post⟩ | ⟨_, _, exhausted⟩
  · exact ⟨e₀, e₁, args, heap, fuel, result, after, lib₀, lib₁, admitted, returns, post⟩
  · have plain : (Library.prog e₀ e₁).NoRethrow := by
      have same : (Library.prog e₀ e₁).fns = [Library.root_floor.fn] := rfl
      unfold Program.NoRethrow
      rw [same]
      decide
    exact (run_quiet plain exhausted).elim

theorem impossible_postcondition {program : Program} {method : Nat} {spec : FnSpec}
    {args : List Value} {heap : Heap} (plain : program.NoRethrow) (admitted : spec.pre args heap)
    (no_result : ∀ result after, ¬spec.post args heap result after) :
    ¬Correct program method spec := by
  intro correct
  obtain ⟨_, outcome⟩ := correct args heap admitted quiet
  rcases outcome with ⟨result, after, _, post⟩ | ⟨_, _, exhausted⟩
  · exact no_result result after post
  · exact run_quiet plain exhausted

theorem observed_return_violates {program : Program} {method fuel : Nat} {spec : FnSpec}
    {args : List Value} {heap after : Heap} {result : Value} (oracle : Oracle)
    (admitted : spec.pre args heap) (observed : call program oracle fuel method args heap = .ok result after)
    (violated : ¬spec.post args heap result after) : ¬Correct program method spec := by
  intro correct
  obtain ⟨witness, outcome⟩ := correct args heap admitted oracle
  unfold call at observed outcome
  have observedMore := (run_mono (Nat.le_max_left fuel witness) (by rw [observed]; simp)).trans observed
  rcases outcome with ⟨value, finalHeap, execution, post⟩ | ⟨_, _, execution⟩
  · have executionMore := (run_mono (Nat.le_max_right fuel witness) (by rw [execution]; simp)).trans execution
    obtain ⟨rfl, rfl⟩ := Res.ok.inj (observedMore.symm.trans executionMore)
    exact violated post
  · have executionMore := (run_mono (Nat.le_max_right fuel witness) (by rw [execution]; simp)).trans execution
    cases observedMore.symm.trans executionMore

theorem caught_exhaustion_is_observed {program : Program} {method fuel : Nat} {spec : FnSpec}
    {args : List Value} {heap after : Heap} {result : Value} (oracle : Oracle)
    (admitted : spec.pre args heap) (observed : call program oracle fuel method args heap = .ok result after)
    (correct : Correct program method spec) : spec.post args heap result after := by
  exact Classical.byContradiction fun violated =>
    observed_return_violates oracle admitted observed violated correct

end ClaimMeaning
