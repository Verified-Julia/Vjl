/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Schoof
import Schoof.Points
import Schoof.Probe
import Schoof.Prepare
import Schoof.Integers
import Schoof.Division
import NumberTheory.PrimeResidues
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Schoof.Specs renaming cardinality → specCardinality
open Schoof.Specs renaming cubic_roots → specCubicRoots
open Schoof.Specs renaming curve_input → specCurveInput
open Schoof.Specs renaming prime_field → specPrimeField

open Vjl Vjl.Logic Vjl.PrimeResidues
namespace Schoof

theorem contract_point_count (p : Nat) (a b result : Int)
    (input : specCurveInput p a b) (post : schoof.ensures p a b result) :
    result = (Nat.card (curve (a : ZMod p) (b : ZMod p)).Point : Int) := by
  have : Fact p.Prime := ⟨by simpa using input_prime input⟩
  have := input_elliptic p input
  exact post.trans (cardinality_eq_points p a b)

theorem sum_bounds (xs : List Int) (f : Int → Int) (k : Int)
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ k) :
    0 ≤ (xs.map f).sum ∧ (xs.map f).sum ≤ xs.length * k :=
  ⟨List.sum_nonneg (by simp [h]), by simpa using List.sum_le_length_nsmul (xs.map f) k (by simp [h])⟩

theorem size_bounds (p a b : Int) (hp : 0 ≤ p) :
    0 ≤ specCardinality p a b ∧ specCardinality p a b ≤ p*p+1 := by
  let xs := irange 0 (p-1)
  have len : (xs.length : Int) = p := by simp [xs, irange, Int.toNat_of_nonneg hp]
  unfold specCardinality
  change 0 ≤ 1 + (xs.map _).sum ∧ 1 + (xs.map _).sum ≤ _
  have h := sum_bounds xs (fun x => (xs.map (fun y =>
    if (y*y-x*x*x-a*x-b).fmod p = 0 then (1:Int) else 0)).sum) p (by
      intro x
      simpa [len] using sum_bounds xs (fun y =>
        if (y*y-x*x*x-a*x-b).fmod p = 0 then (1:Int) else 0) 1 (by intro y; split <;> decide))
  rw [len] at h
  lia

theorem paired (p : Int) (k : Nat) (hp : p = 2*k+1) (f : Int → Int)
    (hf : ∀ y, f (p-y) = f y) :
    ((irange 0 (p-1)).map f).sum ≡ f 0 [ZMOD 2] := by
  let g (j : Nat) := f (j+1)
  have hr : irange 0 (p-1) = (List.range ((k+k)+1)).map (fun i : Nat => (i:Int)) := by
    simp [irange, hp, two_mul]
    rw [show ((k : Int) + k + 1).toNat = k+k+1 by lia]
  rw [hr, List.map_map]
  change ((List.range (k+k+1)).map (fun i : Nat => f i)).sum ≡ _ [ZMOD 2]
  have hs : ((List.range (k+k+1)).map (fun i : Nat => f i)).sum =
      ∑ i ∈ Finset.range (k+k+1), f (i:Int) := by rw [Finset.sum_eq_multiset_sum]; rfl
  rw [hs, Finset.sum_range_succ']
  change (∑ i ∈ Finset.range (k+k), g i) + f 0 ≡ f 0 [ZMOD 2]
  rw [Finset.sum_range_add]
  have hh : (∑ j ∈ Finset.range k, g (k+j)) = ∑ j ∈ Finset.range k, g j := by
    rw [← Finset.sum_range_reflect g k]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    dsimp [g]
    rw [← hf ((k:Int) + j + 1)]
    congr 1
    lia
  rw [hh]
  unfold Int.ModEq
  lia

theorem mirror (p x a b y : Int) : ((p-y)*(p-y)-x*x*x-a*x-b) ≡ (y*y-x*x*x-a*x-b) [ZMOD p] := by
  rw [show (p-y)*(p-y)-x*x*x-a*x-b = (y*y-x*x*x-a*x-b) + p*(p-2*y) by ring]
  simp

theorem sum_congr_mod (xs : List Int) (f g : Int → Int) (h : ∀ x, f x ≡ g x [ZMOD 2]) :
    (xs.map f).sum ≡ (xs.map g).sum [ZMOD 2] := by
  induction xs with
  | nil => rfl
  | cons x _ ih => exact (h x).add ih

theorem order_parity (p a b : Int) (hp : specPrimeField p) :
    specCardinality p a b ≡ 1+specCubicRoots p a b [ZMOD 2] := by
  have h5 := hp.1
  have h2 := hp.2 2 (mem_irange.mpr ⟨le_rfl, by lia⟩)
  rw [Int.fmod_eq_emod_of_nonneg _ (by decide)] at h2
  have hk : p = 2*((p/2).toNat : Int)+1 := by lia
  apply Int.ModEq.add_left
  apply sum_congr_mod
  intro x
  let f (y : Int) : Int := if (y*y-x*x*x-a*x-b).fmod p = 0 then 1 else 0
  have symm (y : Int) : f (p-y) = f y := by
    simp only [f, Int.fmod_eq_emod_of_nonneg _ (show 0 ≤ p by lia), show
      ((p-y)*(p-y)-x*x*x-a*x-b)%p = (y*y-x*x*x-a*x-b)%p from mirror p x a b y]
  simpa [f, neg_mul] using paired p _ hk f symm


theorem crt_digit (n s m l t i : Int) (hm : 0 < m) (hl : 2 ≤ l)
    (hi : (m*i).fmod l = 1) (ht : t = (s-n).fmod l) :
    n % m + m * ((s-t-n%m)*i).fmod l = n % (m*l) := by
  simp only [Int.fmod_eq_emod_of_nonneg _ (show 0 ≤ l by lia)] at *
  have inv : m*i ≡ 1 [ZMOD l] := hi.trans (Int.emod_eq_of_lt (by decide) (by lia)).symm
  have tr : s-n ≡ t [ZMOD l] := ht ▸ (Int.mod_modEq _ _).symm
  have dec := Int.emod_add_mul_ediv n m
  have d : (s-t-n%m)*i ≡ n/m [ZMOD l] := calc
    _ ≡ (s-(s-n)-n%m)*i [ZMOD l] := (((Int.ModEq.refl s).sub tr.symm).sub_right _).mul_right _
    _ = n/m*(m*i) := by
      have : s-(s-n)-n%m = m*(n/m) := by lia
      rw [this]
      ring
    _ ≡ n/m*1 [ZMOD l] := inv.mul_left _
    _ = _ := by ring
  rw [show ((s-t-n%m)*i)%l = (n/m)%l from d]
  have eq := ((Int.mod_modEq (n/m) l).mul_left' (c := m)).add_left (n%m)
  rw [dec] at eq
  have lo := Int.emod_nonneg n hm.ne'
  have hi' := Int.emod_lt_of_pos n hm
  have qlo := Int.emod_nonneg (n/m) (show l ≠ 0 by lia)
  have qhi := Int.emod_lt_of_pos (n/m) (show 0 < l by lia)
  exact (Int.emod_eq_of_lt (by nlinarith [mul_nonneg hm.le qlo])
    (by nlinarith [mul_nonneg hm.le (show 0 ≤ l-1-(n/m)%l by lia)])).symm.trans eq

theorem modulus_measure (p m ell : Int) (hm : 0 < m) (hl : 2 ≤ ell) (h : m ≤ p*p+1) :
    Measure.Lt [(p*p+2-m*ell).toNat] [(p*p+2-m).toNat] := by
  have grow : m < m*ell := by nlinarith [mul_nonneg hm.le (sub_nonneg.mpr hl)]
  exact ⟨by change 1 ≤ 8; decide, Or.inl (by lia)⟩

theorem root_facts (q : Nat) [Fact q.Prime] (a b : Int) :
    rootCubic q a b ≠ [] ∧ 0 < ((rootCubic q a b).length : Int) ∧
      ((rootCommon q a b).length : Int) - 1 = specCubicRoots q a b := by
  obtain ⟨nonempty, count⟩ := root_model q a b
  have positive := List.length_pos_iff.mpr nonempty
  exact ⟨nonempty, by lia, count⟩

open Lean Meta Elab Tactic Vjl.Logic.Verify in
def unifyArguments (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Eq 3 do continue
    let a := (ty.getArg! 1).consumeMData
    let b := (ty.getArg! 2).consumeMData
    let (enc, other, flip) := if a.isAppOfArity ``Ty.enc 2 then (a, b, false) else (b, a, true)
    unless enc.isAppOfArity ``Ty.enc 2 do continue
    let t := enc.getArg! 0
    let x := enc.getArg! 1
    let s ← saveState
    try
      let y ← skeleton (← mkAppM ``Ty.M #[t])
      unless ← isDefEq other (mkApp2 (mkConst ``Ty.enc) t y) do s.restore; continue
      let y ← instantiateMVars y
      if y.hasExprMVar then s.restore; continue
      if x == y then s.restore; continue
      let (l, r) := if flip then (y, x) else (x, y)
      let typed ← mkEq (mkApp2 (mkConst ``Ty.enc) t l) (mkApp2 (mkConst ``Ty.enc) t r)
      let pf := mkApp4 (mkConst ``Ty.enc_inj) t l r (← mkExpectedTypeHint d.toExpr typed)
      let (h, next) ← (← g.assert `henc (← mkEq l r) pf).intro1P
      let next ← next.clear d.fvarId
      let some goals ← tryCases next h | s.restore; continue
      let #[last] := goals | s.restore; continue
      return some last
    catch _ => s.restore
  return none

open Lean Meta Elab Tactic Vjl.Logic.Verify in
elab "bridge_arguments" : tactic => do
  let (_, g) ← (← getMainGoal).intros
  let some g ← prepare g | replaceMainGoal []
  let mut g := g
  for _ in [0:16] do
    let some next ← unifyArguments g | break
    g := next
  replaceMainGoal [g]

theorem field_elements {h : Heap} {r : Nat} {ok : (Int × Int × Int) → Prop}
    {ok' : (Ty.element 38 (Ty.tuple [Ty.big, Ty.big, Ty.big])).M → Prop} {w : List (Int × Int × Int)}
    {typed : List (Ty.element 38 (Ty.tuple [Ty.big, Ty.big, Ty.big])).M} {element : Ty}
    (plain : IsVec h r (View.tuple (Fields.cons View.big (Fields.cons View.big (Fields.one View.big)))).enc ok w
      element)
    (refined : IsVec h r (Ty.element 38 (Ty.tuple [Ty.big, Ty.big, Ty.big])).enc ok' typed element) :
    typed.map (fun y => (y.1, y.2.1, y.2.2.1)) = w := by
  have same := refined.1.symm.trans plain.1
  simp only [Option.some.injEq, Obj.vec.injEq, and_true] at same
  have shape : typed.map (Ty.element 38 (Ty.tuple [Ty.big, Ty.big, Ty.big])).enc =
      (typed.map (fun y => (y.1, y.2.1, y.2.2.1))).map
        (View.tuple (Fields.cons View.big (Fields.cons View.big (Fields.one View.big)))).enc := by
    rw [List.map_map]
    exact List.map_congr_left (fun y _ => rfl)
  rw [shape] at same
  refine (List.map_inj_right (fun x y equal => ?_)).mp same
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  simp only [View.tuple, Fields.cons, Fields.one, View.big, List.cons.injEq, Value.tuple.injEq, Value.big.injEq,
    and_true] at equal
  simp only [Prod.mk.injEq]
  exact equal

set_option maxHeartbeats 2000000 in
theorem verified : Claims := by
  vjl_verify
  vjl_at "root_degree.entry" =>
    have five : (5 : Int) ≤ p := pre.1.1
    obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (by decide) five)
    have large : (2 : Int) ≤ q := le_trans (by decide) five
    have : Fact q.Prime :=
      ⟨prime_of_trial_division (Int.ofNat_le.mp large) (fun d member => pre.1.2 d member)⟩
    clear five
    have trials := pre.1.2
    clear pre
    simp_all only [Obl, in_ring_cons, coefficients_cons, idx_head, idx_second, Prod.mk.injEq, List.length_cons,
      List.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero, fmod_reduced q]
    first
      | done
      | exact prime_field_poly_cons large _ _ (add_canonical q _ _)
      | exact prime_field_poly_cons large _ _ (root_common_canonical q a b)
      | exact prime_field_poly_cons large _ _ (x_canonical large)
      | exact same_ring_cons large _ _ (pow_canonical q _ _) (scale_canonical q _ _)
      | exact same_ring_cons large _ _ (powmod_canonical q (root_cubic_canonical q a b) (root_facts q a b).1 _ _)
          (x_canonical large)
      | exact same_ring_cons large _ _ (root_cubic_canonical q a b) (sub_canonical q _ _)
      | exact same_ring_cons large _ _ (x_canonical large) (root_cubic_canonical q a b)
      | (obtain ⟨_, nonempty, count⟩ := root_facts q a b
         simp only [rootCommon, rootCubic] at nonempty count
         lia)
  case «schoof.entry.inv.loop1.canonical» =>
    rw [Int.fmod_eq_emod_of_nonneg _ (by decide : (0 : Int) ≤ 2), root_degree_post]
    exact (order_parity p a b pre.1).symm
  case «schoof.loop1.inv.loop1.positive» =>
    exact mul_pos positive (lt_of_lt_of_le (by decide) prepare_post₁)
  case «schoof.loop1.inv.loop1.canonical» =>
    rw [canonical]
    apply crt_digit _ _ _ _ _ _ positive prepare_post₁ prepare_post₂
    exact (trace_residue_post p a b res_1.1 prepare_post₃.eta).trans
      (Int.fmod_eq_emod_of_nonneg _ (le_trans (by decide) prepare_post₁)).symm
  case «schoof.loop1.measure.loop1» =>
    exact modulus_measure _ _ _ positive prepare_post₁ ‹modulus ≤ p * p + 1›
  case «schoof.loop1.post(order)» =>
    have h := size_bounds p a b (le_trans (by decide) pre.1.1)
    exact canonical.trans (Int.emod_eq_of_lt h.1 (by lia))
  case «schoof.loop1.pre.trace_residue» =>
    exact ⟨p, a, b, res.1, prepare_post₃.eta⟩
  case «lib_Nemo_GF__i64.Realizable» => exact realize_prime_field
  case «lib_AbstractAlgebra_polynomial_ring__FqField__Symbol__kw_cached_bool.Realizable» => exact realize_polynomial_ring
  case «lib_op_pow__FqPolyRingElem__i64.Realizable» => exact realize_power
  case «lib_op_mul__FqFieldElem__FqPolyRingElem.Realizable» => exact realize_scale
  case «lib_op_add__FqPolyRingElem__FqPolyRingElem.Realizable» => exact realize_sum
  case «lib_op_add__FqPolyRingElem__FqFieldElem.Realizable» => exact realize_shift
  case «lib_op_sub__FqPolyRingElem__FqPolyRingElem.Realizable» => exact realize_difference
  case «lib_powermod__FqPolyRingElem__i64__FqPolyRingElem.Realizable» => exact realize_power_modulo
  case «lib_gcd__FqPolyRingElem__FqPolyRingElem.Realizable» => exact realize_common_divisor
  case «lib_AbstractAlgebra_degree__FqPolyRingElem.Realizable» => exact realize_degree
  case «lib_AbstractAlgebra_residue_ring__FqPolyRing__FqPolyRingElem.Realizable» => exact realize_residue_ring
  case «lib_call__EuclideanRingResidueRing_FqPolyRingElem__FqPolyRingElem.Realizable» => exact realize_residue_class
  case «lib_AbstractAlgebra_lift__EuclideanRingResidueRingElem_FqPolyRingElem.Realizable» => exact realize_lift
  case «lib_op_neg__EuclideanRingResidueRingElem_FqPolyRingElem.Realizable» => exact realize_residue_negation
  case «lib_op_add__EuclideanRingResidueRingElem_FqPolyRingElem__EuclideanRingResidueRingElem_FqPolyRingElem.Realizable» => exact realize_residue_sum
  case «lib_op_sub__EuclideanRingResidueRingElem_FqPolyRingElem__EuclideanRingResidueRingElem_FqPolyRingElem.Realizable» => exact realize_residue_difference
  case «lib_op_mul__EuclideanRingResidueRingElem_FqPolyRingElem__EuclideanRingResidueRingElem_FqPolyRingElem.Realizable» => exact realize_residue_product
  case «lib_op_mul__i64__EuclideanRingResidueRingElem_FqPolyRingElem.Realizable» => exact realize_residue_multiple
  case «lib_op_pow__EuclideanRingResidueRingElem_FqPolyRingElem__i64.Realizable» => exact realize_residue_power
  case «lib_inv__EuclideanRingResidueRingElem_FqPolyRingElem.Realizable» => exact realize_residue_inverse
  case «lib_Hecke_divpol_g_short__EllipticCurve_FqFieldElem__i64__FqPolyRingElem.Realizable» => exact realize_division
  case «lib_i64__ZZRingElem.Realizable» => exact realize_int64
  case «lib_u64__ZZRingElem.Realizable» => exact realize_uint64
  case «lib_cmp__ZZRingElem__ZZRingElem.Realizable» => exact realize_compare
  case «lib_cmp__ZZRingElem__i64.Realizable» => exact realize_compare_signed
  case «lib_cmp__ZZRingElem__u64.Realizable» => exact realize_compare_unsigned
  case «lib_mod__ZZRingElem__u64.Realizable» => exact realize_remainder_unsigned
  case «lib_Nemo_tdivrem__ZZRingElem__ZZRingElem.Realizable» => exact realize_truncated_division
  case «lib_Nemo_fdivrem__ZZRingElem__ZZRingElem.Realizable» => exact realize_floored_division
  case «lib_lcm__ZZRingElem__ZZRingElem.Realizable» => exact realize_lcm
  case «lib_isqrt__ZZRingElem.Realizable» => exact realize_root
  case «lib_Nemo_isqrtrem__ZZRingElem.Realizable» => exact realize_root_remainder
  case «lib_Nemo_next_prime__ZZRingElem.Realizable» => exact realize_next_prime
  case «lib_invmod__big__big.Realizable» => exact realize_modular_inverse
  case «lib_Hecke_elliptic_curve__FqField__vec_FqFieldElem.bridge.post» =>
    bridge_arguments
    rename_i refined
    have agree := field_elements (by assumption) refined
    subst agree
    vjl_bridge
  case «lib_Hecke_elliptic_curve__FqField__vec_FqFieldElem.bridge.post» =>
    bridge_arguments
    rename_i refined
    have agree := field_elements (by assumption) refined
    subst agree
    vjl_bridge
  case «lib_Hecke_elliptic_curve__FqField__vec_FqFieldElem.bridge.post» =>
    bridge_arguments
    rename_i refined
    have agree := field_elements (by assumption) refined
    subst agree
    vjl_bridge
  case «lib_Hecke_elliptic_curve__FqField__vec_FqFieldElem.bridge.post» =>
    bridge_arguments
    rename_i refined
    have agree := field_elements (by assumption) refined
    subst agree
    vjl_bridge
  case «add.bridge.post» =>
    bridge_arguments
    refine ⟨_, _, _, (_, _, _, _, _), rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
    all_goals vjl_bridge
  case «multiple.bridge.post» =>
    bridge_arguments
    refine ⟨_, _, _, (_, _, _, _, _), rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
    all_goals vjl_bridge

end Schoof
