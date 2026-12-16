/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Names
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

set_option Elab.async false

namespace Names

vjl_spec countdown
vjl_loop countdown.loop1
  invariant 0 ≤ n_2 ∧ n_2 ≤ old_n ∧ acc_2 + n_2 = old_acc + n
  decreasing n_2

vjl_spec pick
  requires True
  ensures (flag = true → result = a) ∧ (flag = false → result = b)

vjl_spec usepick

vjl_spec fill1! modifies x
  requires 1 ≤ x.length
  ensures x.length = old_x.length ∧ x⟦1⟧ = 1

vjl_spec twice modifies v w distinct v w
  requires 1 ≤ v.length ∧ 1 ≤ w.length
  ensures result = 2

vjl_spec usetwice

vjl_spec bump!
vjl_loop bump!.loop1
  invariant 1 ≤ i ∧ v.length = old_v.length ∧ lim = v.length
  decreasing n + 1 - i

vjl_spec swap2 returns (x, y)
  ensures x = b ∧ y = a

vjl_spec useswap

vjl_spec status ensures result = 0 ∨ result = -1

/-- warning: vjl: vague_status returns only [-1, 0], but its postcondition does not mention [-1]; a caller that tests the result must also consider every other value -/
#guard_msgs in
vjl_spec vague_status ensures 0 ≤ x → result = 0

vjl_spec usestatus

vjl_program

/--
info: status (function 9, 8 slots)
  self : Ty.sym 20
  x : Ty.int IntTy.i64
  returns Ty.int IntTy.i64; modifies []
  every return is one of [-1, 0]
-/
#guard_msgs in
#vjl_hint status

/--
info: case «usepick.entry.post(res)».«usepick.entry.post»
kind a b : Int
kind_range : IntTy.i64.InRange kind
a_range : IntTy.i64.InRange a
b_range : IntTy.i64.InRange b
pre : usepick.requires kind a b
res : Int
pick_post₁ : kind = 2 → res = a
pick_post₂ : ¬kind = 2 → res = b
⊢ Obl Kind.post "usepick.entry.post(res)" (usepick.ensures kind a b res)
-/
#guard_msgs in
#vjl_vc usepick.entry.Obligations

/--
info: case «useswap.entry.overflow.add(1,1)».«useswap.entry.overflow»
a b : Int
a_range : IntTy.i64.InRange a
b_range : IntTy.i64.InRange b
pre : useswap.requires a b
x y : Int
swap2_post₁ : x = b
swap2_post₂ : y = a
⊢ Obl Kind.overflow "useswap.entry.overflow.add(1,1)@L80" (IntTy.i64.InRange (↑1 + 1))
case «useswap.entry.overflow.add(2,1)».«useswap.entry.overflow.2»
a b : Int
a_range : IntTy.i64.InRange a
b_range : IntTy.i64.InRange b
pre : useswap.requires a b
x y : Int
swap2_post₁ : x = b
swap2_post₂ : y = a
⊢ Obl Kind.overflow "useswap.entry.overflow.add(2,1)@L80" (IntTy.i64.InRange (↑2 + 1))
case «useswap.entry.overflow.sub(y,x)».«useswap.entry.overflow.3»
a b : Int
a_range : IntTy.i64.InRange a
b_range : IntTy.i64.InRange b
pre : useswap.requires a b
x y : Int
swap2_post₁ : x = b
swap2_post₂ : y = a
⊢ Obl Kind.overflow "useswap.entry.overflow.sub(y,x)@L81" (IntTy.i64.InRange (y - x))
case «useswap.entry.post.sub(y,x)».«useswap.entry.post»
a b : Int
a_range : IntTy.i64.InRange a
b_range : IntTy.i64.InRange b
pre : useswap.requires a b
x y : Int
swap2_post₁ : x = b
swap2_post₂ : y = a
⊢ Obl Kind.post "useswap.entry.post.sub(y,x)" (useswap.ensures a b (y - x))
-/
#guard_msgs in
#vjl_vc useswap.entry.Obligations

/--
info: case «bump!.loop1.bounds.v[i]».«bump!.loop1.bounds»
old_v : List Int
n : Int
old_v_elems : ∀ (x : Int), x ∈ old_v → IntTy.i64.InRange x
old_v_len : IntTy.i64.InRange ↑old_v.length
n_range : IntTy.i64.InRange n
pre : bump!.requires old_v n
v : List Int
v_elems : ∀ (x : Int), x ∈ v → IntTy.i64.InRange x
v_len : IntTy.i64.InRange ↑v.length
i lim : Int
i_range : IntTy.i64.InRange i
lim_range : IntTy.i64.InRange lim
lim_def : lim = ↑old_v.length
inv₁ : 1 ≤ i
inv₂ : v.length = old_v.length
inv₃ : lim = ↑v.length
a✝¹ : i ≤ n
a✝ : i ≤ lim
⊢ Obl Kind.bounds "bump!.loop1.bounds.v[i]@L50" (1 ≤ i ∧ i ≤ ↑v.length)
case «bump!.loop1.overflow.add(i)».«bump!.loop1.overflow»
old_v : List Int
n : Int
old_v_elems : ∀ (x : Int), x ∈ old_v → IntTy.i64.InRange x
old_v_len : IntTy.i64.InRange ↑old_v.length
n_range : IntTy.i64.InRange n
pre : bump!.requires old_v n
v : List Int
v_elems : ∀ (x : Int), x ∈ v → IntTy.i64.InRange x
v_len : IntTy.i64.InRange ↑v.length
i lim : Int
i_range : IntTy.i64.InRange i
lim_range : IntTy.i64.InRange lim
lim_def : lim = ↑old_v.length
inv₁ : 1 ≤ i
inv₂ : v.length = old_v.length
inv₃ : lim = ↑v.length
a✝¹ : i ≤ n
a✝ : i ≤ lim
⊢ Obl Kind.overflow "bump!.loop1.overflow.add(i)@L52" (IntTy.i64.InRange (i + 1))
case «bump!.loop1.inv.loop1»
old_v : List Int
n : Int
old_v_elems : ∀ (x : Int), x ∈ old_v → IntTy.i64.InRange x
old_v_len : IntTy.i64.InRange ↑old_v.length
n_range : IntTy.i64.InRange n
pre : bump!.requires old_v n
v : List Int
v_elems : ∀ (x : Int), x ∈ v → IntTy.i64.InRange x
v_len : IntTy.i64.InRange ↑v.length
i lim : Int
i_range : IntTy.i64.InRange i
lim_range : IntTy.i64.InRange lim
lim_def : lim = ↑old_v.length
inv₁ : 1 ≤ i
inv₂ : v.length = old_v.length
inv₃ : lim = ↑v.length
a✝¹ : i ≤ n
a✝ : i ≤ lim
⊢ Obl Kind.inv "bump!.loop1.inv.loop1" (1 ≤ i + 1 ∧ v⟦i ↦ 0⟧.length = old_v.length ∧ lim = ↑v⟦i ↦ 0⟧.length)
case «bump!.loop1.measure.loop1»
old_v : List Int
n : Int
old_v_elems : ∀ (x : Int), x ∈ old_v → IntTy.i64.InRange x
old_v_len : IntTy.i64.InRange ↑old_v.length
n_range : IntTy.i64.InRange n
pre : bump!.requires old_v n
v : List Int
v_elems : ∀ (x : Int), x ∈ v → IntTy.i64.InRange x
v_len : IntTy.i64.InRange ↑v.length
i lim : Int
i_range : IntTy.i64.InRange i
lim_range : IntTy.i64.InRange lim
lim_def : lim = ↑old_v.length
inv₁ : 1 ≤ i
inv₂ : v.length = old_v.length
inv₃ : lim = ↑v.length
a✝¹ : i ≤ n
a✝ : i ≤ lim
⊢ Obl Kind.measure "bump!.loop1.measure.loop1" (Measure.Lt [(n + 1 - (i + 1)).toNat] [(n + 1 - i).toNat])
case «bump!.loop1.overflow.add(i).2».«bump!.loop1.overflow.2»
old_v : List Int
n : Int
old_v_elems : ∀ (x : Int), x ∈ old_v → IntTy.i64.InRange x
old_v_len : IntTy.i64.InRange ↑old_v.length
n_range : IntTy.i64.InRange n
pre : bump!.requires old_v n
v : List Int
v_elems : ∀ (x : Int), x ∈ v → IntTy.i64.InRange x
v_len : IntTy.i64.InRange ↑v.length
i lim : Int
i_range : IntTy.i64.InRange i
lim_range : IntTy.i64.InRange lim
lim_def : lim = ↑old_v.length
inv₁ : 1 ≤ i
inv₂ : v.length = old_v.length
inv₃ : lim = ↑v.length
a✝¹ : i ≤ n
a✝ : ¬i ≤ lim
⊢ Obl Kind.overflow "bump!.loop1.overflow.add(i).2@L52" (IntTy.i64.InRange (i + 1))
case «bump!.loop1.inv.loop1.2»
old_v : List Int
n : Int
old_v_elems : ∀ (x : Int), x ∈ old_v → IntTy.i64.InRange x
old_v_len : IntTy.i64.InRange ↑old_v.length
n_range : IntTy.i64.InRange n
pre : bump!.requires old_v n
v : List Int
v_elems : ∀ (x : Int), x ∈ v → IntTy.i64.InRange x
v_len : IntTy.i64.InRange ↑v.length
i lim : Int
i_range : IntTy.i64.InRange i
lim_range : IntTy.i64.InRange lim
lim_def : lim = ↑old_v.length
inv₁ : 1 ≤ i
inv₂ : v.length = old_v.length
inv₃ : lim = ↑v.length
a✝¹ : i ≤ n
a✝ : ¬i ≤ lim
⊢ Obl Kind.inv "bump!.loop1.inv.loop1.2" (1 ≤ i + 1 ∧ v.length = old_v.length ∧ lim = ↑v.length)
case «bump!.loop1.measure.loop1.2»
old_v : List Int
n : Int
old_v_elems : ∀ (x : Int), x ∈ old_v → IntTy.i64.InRange x
old_v_len : IntTy.i64.InRange ↑old_v.length
n_range : IntTy.i64.InRange n
pre : bump!.requires old_v n
v : List Int
v_elems : ∀ (x : Int), x ∈ v → IntTy.i64.InRange x
v_len : IntTy.i64.InRange ↑v.length
i lim : Int
i_range : IntTy.i64.InRange i
lim_range : IntTy.i64.InRange lim
lim_def : lim = ↑old_v.length
inv₁ : 1 ≤ i
inv₂ : v.length = old_v.length
inv₃ : lim = ↑v.length
a✝¹ : i ≤ n
a✝ : ¬i ≤ lim
⊢ Obl Kind.measure "bump!.loop1.measure.loop1.2" (Measure.Lt [(n + 1 - (i + 1)).toNat] [(n + 1 - i).toNat])
case «bump!.loop1.post()».«bump!.loop1.post»
old_v : List Int
n : Int
old_v_elems : ∀ (x : Int), x ∈ old_v → IntTy.i64.InRange x
old_v_len : IntTy.i64.InRange ↑old_v.length
n_range : IntTy.i64.InRange n
pre : bump!.requires old_v n
v : List Int
v_elems : ∀ (x : Int), x ∈ v → IntTy.i64.InRange x
v_len : IntTy.i64.InRange ↑v.length
i lim : Int
i_range : IntTy.i64.InRange i
lim_range : IntTy.i64.InRange lim
lim_def : lim = ↑old_v.length
inv₁ : 1 ≤ i
inv₂ : v.length = old_v.length
inv₃ : lim = ↑v.length
a✝ : ¬i ≤ n
⊢ Obl Kind.post "bump!.loop1.post()" (bump!.ensures old_v v n ())
-/
#guard_msgs in
#vjl_vc bump!.loop1.Obligations

example : twice.entry.Obligations := by
  vjl_vc
  vjl_at "twice.entry.bounds" => exact ⟨Int.le_refl 1, by lia⟩
  case «twice.entry.overflow.add(x')» =>
    show IntTy.i64.InRange (x'_1⟦1⟧ + x'⟦1⟧)
    rw [fill1!_post₂_1, fill1!_post₂, inRange_i64]
    lia
  case «twice.entry.post.add(x')» =>
    show x'_1⟦1⟧ + x'⟦1⟧ = 2
    rw [fill1!_post₂_1, fill1!_post₂]
    rfl

example : pick.entry.Obligations := by
  vjl_vc
  case «pick.entry.post(a)» => exact ⟨fun _ => rfl, fun h => by simp_all⟩
  case «pick.entry.post(b)» => exact ⟨fun h => by simp_all, fun _ => rfl⟩

example : bump!.loop1.Obligations := by
  vjl_vc
  run_tac do
    let gs ← Lean.Elab.Tactic.getGoals
    for g in gs do
      for n in VC.tagNames (← g.getTag) do
        unless (← VC.findCase? gs (.mkSimple n)) == some g do throwError "case «{n}» selects another goal"
  case «bump!.loop1.bounds.v[i]» => exact ⟨inv₁, by lia⟩
  case «bump!.loop1.overflow.2» =>
    guard_target =ₛ Obl .overflow "bump!.loop1.overflow.add(i).2@L52" (IntTy.i64.InRange (i + 1))
    vjl_close2
  all_goals (vjl_unfold <;> vjl_close2)

/-- error: vjl_at: no goal is named nope… -/
#guard_msgs in
example : pick.entry.Obligations := by
  vjl_vc
  vjl_at "nope" => skip

theorem verified : Claims := by
  vjl_verify
  all_goals (show _ → _; intro h; simp_all)

end Names
