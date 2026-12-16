/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.StrideFill
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

namespace StrideFill

structure Fill (tab old_tab : List Int) (r l v step j : Int) : Prop where
  len : tab.length = old_tab.length
  step_eq : step = 2 ^ l.toNat
  start : r ≤ j
  phase : j % step = r
  vals : Tabulates tab 0 tab.length (fun t => if t % step = r ∧ t < j then v else old_tab⟦t + 1⟧)

vjl_spec stride_fill!
vjl_loop stride_fill!.loop1
  invariant Fill tab old_tab r l v step j
  decreasing (old_tab.length - j).toNat
vjl_program

theorem step_value {l : Int} (h0 : 0 ≤ l) (h1 : l ≤ 30) :
    IntTy.i64.wrap (BitOp.apply .i64 .shl 1 (IntTy.u8.wrap l)) = 2 ^ l.toNat := by
  rw [IntTy.wrap_eq_self (show IntTy.u8.InRange l by lia), BitOp.shl_one h0 (by lia)]

theorem verified : Claims := by
  vjl_verify
  case «stride_fill!.entry.inv.loop1.phase» =>
    rw [step_value pre₁ pre₂, Int.emod_eq_of_lt pre₃ pre₄]
  case «stride_fill!.entry.inv.loop1.vals» =>
    rw [step_value pre₁ pre₂]
    exact Tabulates.start_mod (fun _ _ _ => rfl) (Int.le_refl 0) (Int.le_refl r) pre₄ _
  case «stride_fill!.loop1.inv.loop1.phase» =>
    rw [← Int.emod_eq_add_self_emod, phase]
  case «stride_fill!.loop1.inv.loop1.vals» =>
    rw [length_iset]
    exact vals.stride_mod (Int.le_refl 0) rfl (by rw [step_eq]; exact two_pow_pos _) phase (by lia) (by lia) rfl
  case «stride_fill!.loop1.post().2» =>
    intro t ht
    rw [mem_irange] at ht
    have hstep := two_pow_pos l.toNat
    have e := (vals.finish_mod (by lia)) t ht.1 (by lia)
    dsimp only at e
    rw [step_eq] at e
    refine ⟨pre₁, ?_⟩
    rw [e, Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hstep)]
    by_cases h : t % 2 ^ l.toNat = r
    · rw [ite_eq_left h, ite_eq_left ⟨pre₁, h⟩]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.2)]

end StrideFill
