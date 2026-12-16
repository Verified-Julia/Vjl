/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Primitives.Arithmetic
import Vjl.Proof.Float64

namespace Vjl.Logic

variable {c : RCtx} {st : St} {env : Env} {h : Heap} {K : SVal → St → Prop}
  {vs : List SVal} {ws : List Value}

theorem Enc.raw_inv (e : SVal.Enc objs (.raw v) w) : w = v := by
  cases e
  rfl

theorem symFloat1_sound {p : Prim} {step : Binary64 → St → Out}
    (args : SVal.Encs st.objs vs ws) (obligation : (symFloat1 step vs st).run K)
    (rule : ∀ a, (step a st).run K → SymOk c st env K (p [.float a] h)) :
    SymOk c st env K (p ws h) := by
  unfold symFloat1 at obligation
  split at obligation
  · obtain ⟨w, rfl, hw⟩ := Encs.one args
    rw [Enc.raw_inv hw]
    exact rule _ obligation
  · exact obligation.elim

theorem symFloat2_sound {p : Prim} {value : Binary64 → Binary64 → SVal}
    (args : SVal.Encs st.objs vs ws) (obligation : (symFloat2 value vs st).run K)
    (rule : ∀ a b, K (value a b) st → SymOk c st env K (p [.float a, .float b] h)) :
    SymOk c st env K (p ws h) := by
  unfold symFloat2 at obligation
  split at obligation
  · obtain ⟨x, y, rfl, hx, hy⟩ := Encs.two args
    rw [Enc.raw_inv hx, Enc.raw_inv hy]
    exact rule _ _ obligation
  · exact obligation.elim

theorem symIntToFloat_sound (make : Int → Binary64) (rep : St.Rep c st env h) (args : SVal.Encs st.objs vs ws)
    (obligation : (symIntToFloat make vs st).run K) : SymOk c st env K (Prim.intToFloat make ws h) := by
  unfold symIntToFloat at obligation
  split at obligation
  · obtain ⟨w, rfl, hw⟩ := Encs.one args
    rw [(Enc.int_inv hw).1]
    exact SymOk.pure rep .raw obligation
  · exact obligation.elim

theorem decompose_ranges (a : Binary64) :
    IntTy.i64.InRange a.decompose.1 ∧ IntTy.i64.InRange a.decompose.2.1 ∧ IntTy.i64.InRange a.decompose.2.2 := by
  have mantissa := a.significand_lt
  change a.significand < 2 ^ 53 at mantissa
  obtain ⟨scale_lo, scale_hi⟩ := a.scale_bounds
  simp only [Binary64.decompose, IntTy.InRange]
  split <;> (try split) <;> (try split) <;>
    simp [IntTy.min, IntTy.max, IntTy.bits, IntTy.signed] <;> lia

theorem symStrEq_sound (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symStrEq vs st).run K) : SymOk c st env K (Prim.strEq ws h) := by
  unfold symStrEq at H
  split at H
  · obtain ⟨wa, wb, rfl, ha, hb⟩ := Encs.two hvs
    rw [Enc.raw_inv ha, Enc.raw_inv hb]
    exact SymOk.pure hR (.prop (by simp)) H
  · exact H.elim

end Vjl.Logic
