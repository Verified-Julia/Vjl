/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Clock
import Vjl.Proof.Sound

open Vjl

namespace ClockTest

def clock : Library := fun o _ heap => .ok (.int .u64 (if o [true] then 1 else 0)) heap

def firstTick : Oracle := fun q => q == [true]

theorem clock_meets_contract : LibSpec clock Clock.lib_time_ns__noargs.spec := by
  intro o args heap ⟨called, _⟩
  subst called
  refine ⟨_, heap, rfl, if o [true] then 1 else 0, rfl, rfl, ?_, Frame.refl _ _, trivial⟩
  show IntTy.u64.InRange _
  split <;> decide +kernel

theorem two_readings_differ :
    call (Clock.prog clock) firstTick 4 Clock.elapsed.id [Clock.elapsed.self] [] = .ok (.int .u64 1) [] := by
  rfl

theorem elapsed_is_not_verified : ¬Clock.elapsed.Claim := by
  intro claim
  obtain ⟨fuel, outcome⟩ := claim clock clock_meets_contract [Clock.elapsed.self] [] ⟨rfl, trivial⟩ firstTick
  have reading := two_readings_differ
  unfold call at outcome reading
  have observed := (run_mono (Nat.le_max_left 4 fuel) (by rw [reading]; simp)).trans reading
  rcases outcome with ⟨value, after, execution, post⟩ | ⟨_, _, execution⟩
  · have executed := (run_mono (Nat.le_max_right 4 fuel) (by rw [execution]; simp)).trans execution
    obtain ⟨rfl, rfl⟩ := Res.ok.inj (observed.symm.trans executed)
    obtain ⟨result, _, encoded, _, _, zero⟩ := post
    cases encoded
    cases zero
  · have executed := (run_mono (Nat.le_max_right 4 fuel) (by rw [execution]; simp)).trans execution
    cases observed.symm.trans executed

end ClockTest
