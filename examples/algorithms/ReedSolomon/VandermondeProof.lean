/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.Program

open Polynomial Matrix Vjl Vjl.Logic

noncomputable section

namespace ReedSolomon

namespace MagnitudeRepair

private theorem actual_degree {received original locator : List Int} {d : Int}
    (hd : DegreeResult locator d)
    (located : bytePolynomial locator = errorLocator (errorSupport received original) rsPoint) :
    d = (errorSupport received original).card := by
  have zero := errorLocator_coeff_zero (errorSupport received original) rsPoint
  have ne : bytePolynomial locator ≠ 0 := by
    rw [located]
    intro eq
    simp [eq] at zero
  have cutoff := hd.value
  have trim_nonempty : locator.take (d+1).toNat ≠ [] :=
    fun eq => ne (by rw [← cutoff, eq, bytePolynomial_nil])
  have deg := canonical_degree hd.normalized trim_nonempty
  rw [cutoff, located, errorLocator_natDegree _ _ (fun j _ => rsPoint_ne_zero j)] at deg
  have lo := hd.lower
  have hi := hd.upper
  rw [List.length_take_of_le (by lia)] at deg
  lia

private theorem no_errors {received original : List Int} (len : original.length = received.length)
    (empty : (errorSupport received original).card = 0) : received = original := by
  have none := Finset.card_eq_zero.mp empty
  apply List.ext_getElem len.symm
  intro j hj hk
  have missing : (⟨j,hj⟩ : Fin received.length) ∉ errorSupport received original := by simp [none]
  have eq : received.getD j 0 = original.getD j 0 := by
    by_contra ne
    exact missing (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩)
  rwa [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] at eq

theorem small_degree {received s locator : List Int} {d : Int} (hd : DegreeResult locator d)
    (small : d ≤ 0) : RepairsErrors received s locator received := by
  intro x _ len _ _ loc
  have deg := actual_degree hd loc
  exact no_errors len (by lia)

theorem too_many {received s locator : List Int} {d : Int} (hd : DegreeResult locator d)
    (excess : (s.length : Int) < 2 * d) : RepairsErrors received s locator received := by
  intro x _ _ bounded _ loc
  have deg := actual_degree hd loc
  lia

theorem inconsistent_roots {received s locator pos : List Int} {d : Int} (hd : DegreeResult locator d)
    (hn : received.length ≤ 255) (roots : pos = rootPositions locator received.length)
    (mismatch : (pos.length : Int) ≠ d) : RepairsErrors received s locator received := by
  intro x _ _ _ _ loc
  have deg := actual_degree hd loc
  have card := roots_card hn loc
  rw [← roots] at card
  lia

theorem regular {p s m : List Int} {n : ℕ} (valid : ValidPositions p n) (hn : n ≤ 255)
    (built : MagnitudeMatrixResult p s m) : (coefficients (augmented p.length m)).det ≠ 0 := by
  rw [built.coefficients]
  exact magnitudeMatrix_nonsingular valid hn

theorem repaired {received s locator p m solution out : List Int} {d : Int}
    (wn : received.length ≤ 255) (roots : p = rootPositions locator received.length)
    (dim : d = p.length) (enough : p.length ≤ s.length) (built : MagnitudeMatrixResult p s m)
    (red : ReducedSystem m d solution) (nonempty : solution ≠ [])
    (result : AppliedMagnitudes received p solution out p.length) :
    RepairsErrors received s locator out := by
  intro x xtypes xlen _ observed located
  have valid : ValidPositions p received.length := roots ▸ rootPositions_valid _ _
  have real := true_magnitudes wn valid located roots enough observed built
  have actual := red.solution nonempty
  rw [dim, Int.toNat_natCast] at actual
  have det := regular valid wn built
  have unit := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det)
  have magnitudes := Matrix.mulVec_injective_of_isUnit unit (actual.trans real.symm)
  let e := pointsEquiv wn located roots valid
  apply eq_of_error_values xtypes xlen result.size
  · intro i bad
    obtain ⟨j, hj⟩ := e.surjective ⟨i, bad⟩
    have same : positionIndex valid j = i := congrArg Subtype.val hj
    have slot : magnitudeSlot p j = i.val := congrArg Fin.val same
    have amount := congrFun magnitudes j
    change magnitudeAt p solution j = errorAmplitude received x (positionIndex valid j) at amount
    simpa only [slot, amount, same, sub_eq_add_neg, gf_neg] using result.corrected j j.isLt
  · intro i good
    apply result.untouched
    intro j _ eq
    exact good ((Fin.ext eq : positionIndex valid j = i) ▸ (e j).property)

end MagnitudeRepair

private theorem chien_test {loc : List Int} {point inv result : Int} {j : ℕ}
    (hp : IntTy.u8.InRange point) (pos : ofInt point = alpha ^ j)
    (hi : inv = Specs.rs_field_pow point 254)
    (value : result = toInt ((bytePolynomial loc).eval (ofInt inv))) :
    result = 0 ↔ (bytePolynomial loc).eval (alpha ^ j)⁻¹ = 0 := by
  rw [value, hi, fieldPow hp, ofInt_toInt, show (254 : Int).toNat = 254 by decide, ← gf_inv_eq_pow,
    pos, toInt_eq_zero_iff]

theorem rs_error_positions.proof : rs_error_positions.Obligations := by
  vjl_vc
  all_goals vjl_unfold
  all_goals try vjl_close2
  all_goals unfold Obl
  case «rs_error_positions.entry.inv.loop1.roots» => rfl
  case «rs_error_positions.loop1.overflow(positions)» =>
    have size := rootPositions_length locator (i-1).toNat
    rw [← roots] at size
    norm_num [IntTy.max, IntTy.signed, IntTy.bits]
    lia
  case «rs_error_positions.loop1.inv.loop1.roots» | «rs_error_positions.loop1.inv.loop1.2.roots» =>
    have test := chien_test ‹IntTy.u8.InRange point› value
      ‹_ = Specs.rs_field_pow point 254› ‹_ = toInt ((bytePolynomial locator).eval _)›
    have inc : (i+1-1).toNat = (i-1).toNat+1 := by lia
    rw [inc, rootPositions_succ, ← roots]
    first
    | rw [if_pos (test.mp (by assumption))]
      congr 2
      lia
    | rw [if_neg (mt test.mpr (by assumption))]
  case «rs_error_positions.loop1.inv.loop1.value» | «rs_error_positions.loop1.inv.loop1.2.value» =>
    have inc : (i+1-1).toNat = (i-1).toNat+1 := by lia
    rw [‹res = _›, fieldMul ‹_› (by decide), ofInt_toInt, ofInt_two, value, inc, pow_succ]
  case «rs_error_positions.loop1.post(positions)» =>
    rw [roots, show (i-1).toNat = n.toNat by lia]

namespace MagnitudeRepair

private theorem matrix_input {received s locator pos : List Int} {d : Int}
    (wn : received.length ≤ 255) (sn : s.length ≤ 254) (roots : pos = rootPositions locator received.length)
    (count : (pos.length : Int) = d) (enough : ¬2*d > s.length) : MatrixInput pos s := by
  have valid : ValidPositions pos received.length := roots ▸ rootPositions_valid .. 
  refine ⟨by lia, by lia, ?_⟩
  intro p hp
  obtain ⟨lo, hi⟩ := valid.2 _ hp
  exact ⟨lo, by lia⟩

private theorem shape {s pos m : List Int} {d : Int} (sn : s.length ≤ 254)
    (count : (pos.length : Int) = d) (posd : ¬d ≤ 0) (enough : ¬2*d > s.length)
    (built : MagnitudeMatrixResult pos s m) : MatrixShape m d := by
  refine ⟨by lia, by lia, ?_⟩
  rw [built.size, Nat.cast_mul, Nat.cast_add, count, Nat.cast_one]

private theorem no_failure {received locator pos s m solution : List Int} {d : Int}
    (wn : received.length ≤ 255) (roots : pos = rootPositions locator received.length)
    (count : (pos.length : Int) = d) (built : MagnitudeMatrixResult pos s m)
    (reduced : ReducedSystem m d solution) : solution ≠ [] := by
  apply reduced.success.mpr
  rw [← count, Int.toNat_natCast]
  exact regular (roots ▸ rootPositions_valid ..) wn built

private theorem update_input {received locator pos s m solution : List Int} {d : Int}
    (wn : received.length ≤ 255) (sn : s.length ≤ 254) (roots : pos = rootPositions locator received.length)
    (count : (pos.length : Int) = d) (enough : ¬2*d > s.length)
    (built : MagnitudeMatrixResult pos s m) (red : ReducedSystem m d solution) :
    MagnitudeInput received pos solution :=
  ⟨wn, roots ▸ rootPositions_valid .., by lia, (red.size (no_failure wn roots count built red)).trans built.size⟩

end MagnitudeRepair

theorem rs_vandermonde_repair.proof : rs_vandermonde_repair.Obligations := by
  vjl_vc
  case «rs_vandermonde_repair.entry.post(received)» => exact MagnitudeRepair.small_degree ‹_› ‹_›
  case «rs_vandermonde_repair.entry.post(received).2» => exact MagnitudeRepair.too_many ‹_› ‹_›
  case «rs_vandermonde_repair.entry.post(received).3» => exact MagnitudeRepair.inconsistent_roots ‹_› ‹_› ‹_› ‹_›
  case «rs_vandermonde_repair.entry.pre.rs_vandermonde_matrix» =>
    exact MagnitudeRepair.matrix_input ‹_› ‹_› ‹_› (not_not.mp ‹_›) ‹_›
  case «rs_vandermonde_repair.entry.pre.rs_reduce_system» =>
    exact MagnitudeRepair.shape ‹_› (not_not.mp ‹_›) ‹_› ‹_› ‹_›
  case «rs_vandermonde_repair.entry.post(received).4» =>
    have active := MagnitudeRepair.no_failure ‹received.length ≤ 255›
      ‹_ = rootPositions locator (received.length : Int).toNat› (not_not.mp ‹_›) ‹MagnitudeMatrixResult ..›
      ‹ReducedSystem ..›
    exact False.elim (active (List.length_eq_zero_iff.mp ‹_›))
  case «rs_vandermonde_repair.entry.pre.rs_apply_magnitudes» =>
    exact MagnitudeRepair.update_input ‹_› ‹_› ‹_› (not_not.mp ‹_›) ‹_› ‹_› ‹_›
  case «rs_vandermonde_repair.entry.post(res)» =>
    have red := ‹ReducedSystem ..›
    apply MagnitudeRepair.repaired ‹_› ‹_› (by symm; exact not_not.mp ‹_›) _ ‹_› red _ ‹_›
    · lia
    · exact fun z => ‹¬_ = 0› (List.length_eq_zero_iff.mpr z)
  all_goals vjl_close2

private theorem getD_set_here (p : List Int) (n : ℕ) (v : Int) (hn : n < p.length) :
    (p.set n v).getD n 0 = v := by
  simp [List.getD_eq_getElem?_getD, hn]

private theorem getD_set_away (p : List Int) {i j : ℕ} (v : Int) (hne : j ≠ i) :
    (p.set i v).getD j 0 = p.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]

private theorem position_read {p : List Int} {j : Int} (lo : 0 ≤ j) (hi : j < p.length) :
    p⟦j+1⟧ = p.get ⟨j.toNat, by lia⟩ := by
  unfold idx
  rw [Int.add_sub_cancel, List.getD_eq_getElem _ _ (by lia)]
  rfl

private theorem address_rhs {row n : Int} (hr : 0 ≤ row) (hn : 0 ≤ n) :
    ((row+1)*(n+1)-1).toNat = row.toNat * (n.toNat+1) + n.toNat := by
  rw [show (row+1)*(n+1)-1 = row*(n+1)+n by ring, Int.toNat_add (mul_nonneg hr (by lia)) hn,
    Int.toNat_mul hr (by lia), show (n+1).toNat = n.toNat+1 by lia]

private theorem shape_bound {n : Int} (lo : 0 ≤ n) (hi : n ≤ 127) :
    0 ≤ n*(n+1) ∧ n*(n+1) ≤ 16256 := by
  refine ⟨mul_nonneg lo (by lia), ?_⟩
  exact mul_le_mul hi (by lia : n+1 ≤ 128) (by lia) (by decide : (0 : Int) ≤ 127)

private theorem row_bound {row n : Int} (lo : 0 ≤ row) (hi : row < n) :
    0 ≤ row*(n+1) ∧ row*(n+1)+(n+1) ≤ n*(n+1) := by
  refine ⟨mul_nonneg lo (by lia), ?_⟩
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right (by lia) (by lia)

namespace AppliedMagnitudes

theorem initial (received pos solution : List Int) : AppliedMagnitudes received pos solution received 0 :=
  ⟨rfl, fun _ hj => False.elim (Nat.not_lt_zero _ hj), fun _ _ => rfl⟩

theorem write {received p solution out : List Int} {j : Fin p.length}
    (valid : ValidPositions p received.length) (h : AppliedMagnitudes received p solution out j.val)
    {v : Int} (value : v = toInt (ofInt (received.getD (magnitudeSlot p j) 0) + magnitudeAt p solution j)) :
    AppliedMagnitudes received p solution (out.set (magnitudeSlot p j) v) (j.val+1) := by
  have fits : magnitudeSlot p j < out.length := h.size ▸ (positionIndex valid j).isLt
  refine ⟨(List.length_set ..).trans h.size, ?_, ?_⟩
  · intro l hl
    by_cases eq : l = j
    · subst l
      rw [getD_set_here _ _ _ fits, value]
    · have diff : magnitudeSlot p l ≠ magnitudeSlot p j :=
        fun he => eq (positionIndex_injective valid (Fin.ext he))
      rw [getD_set_away _ _ diff]
      exact h.corrected l (by have := Fin.val_ne_of_ne eq; lia)
  · intro k absent
    rw [getD_set_away _ _ (Ne.symm (absent j (by lia)))]
    exact h.untouched k (fun l hl => absent l (by lia))

end AppliedMagnitudes

namespace MagnitudeLoop

theorem initial {received p solution : List Int} (h : MagnitudeInput received p solution) :
    MagnitudeLoop received p solution received p.length (p.length+1) 0 :=
  ⟨h, rfl, rfl, ⟨by decide, Int.natCast_nonneg _⟩, AppliedMagnitudes.initial ..⟩

theorem advance {received p solution out : List Int} {n width j : Int}
    (h : MagnitudeLoop received p solution out n width j) (go : j < n) :
    MagnitudeLoop received p solution
      out⟦p⟦j+1⟧ ↦ IntTy.u8.wrap (BitOp.apply .u8 .xor received⟦p⟦j+1⟧⟧ solution⟦(j+1)*width⟧)⟧ n width (j+1) := by
  obtain ⟨lo, hi⟩ := h.cursor
  have dim := h.dim
  let slot : Fin p.length := ⟨j.toNat, by lia⟩
  have pos := position_read (p := p) lo (by lia)
  have next : (j+1).toNat = slot.val+1 := by change _ = j.toNat+1; lia
  refine ⟨h.input, dim, h.stride, ⟨by lia, by lia⟩, ?_⟩
  rw [next, pos]
  apply AppliedMagnitudes.write (j := slot) h.input.positions h.written
  rw [fieldXor]
  have address : ((j+1)*width-1).toNat = slot.val*(p.length+1)+p.length := by
    rw [h.stride, address_rhs lo (show 0 ≤ n by lia), dim]
    rfl
  simp only [idx, magnitudeSlot, magnitudeAt, rightHandSide, augmented, Fin.val_last, address]
  rfl

theorem access {received p solution out : List Int} {n width j : Int}
    (h : MagnitudeLoop received p solution out n width j) (go : j < n) :
    1 ≤ p⟦j+1⟧ ∧ p⟦j+1⟧ ≤ received.length ∧ p⟦j+1⟧ ≤ out.length ∧
      1 ≤ (j+1)*width ∧ (j+1)*width ≤ solution.length ∧ (j+1)*width ≤ 16256 := by
  have dim := h.dim
  have lo := h.cursor.1
  have hi := h.input.dim
  obtain ⟨a,b⟩ := h.input.positions.2 _ (position_read (p := p) lo (show j < p.length by lia) ▸ List.get_mem p _)
  have hs : (solution.length : Int) = n*(n+1) := by
    rw [dim, h.input.size, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have bound := row_bound lo go
  have bounds := shape_bound (n := n) (by lia) (by lia)
  rw [h.stride, add_one_mul, h.written.size]
  exact ⟨a,b,b,by lia,by lia,by lia⟩

end MagnitudeLoop

theorem rs_apply_magnitudes.proof : rs_apply_magnitudes.Obligations := by
  vjl_vc
  case «rs_apply_magnitudes.entry.inv.loop1» => exact MagnitudeLoop.initial ‹_›
  case «rs_apply_magnitudes.loop1.inv.loop1» => exact MagnitudeLoop.advance ‹_› ‹_›
  case «rs_apply_magnitudes.loop1.post(out)» =>
    have h := ‹MagnitudeLoop ..›
    have eq := h.dim
    obtain ⟨lo,hi⟩ := h.cursor
    simpa only [show positions.length = j.toNat by lia] using h.written
  all_goals try vjl_close2
  all_goals
    have acc := MagnitudeLoop.access (h := ‹MagnitudeLoop ..›) (go := ‹j < n›)
    have dim := (‹MagnitudeLoop ..›).dim
    have stride := (‹MagnitudeLoop ..›).stride
    have cursor := (‹MagnitudeLoop ..›).cursor
    have bound := (‹MagnitudeInput ..›).dim
    unfold Obl
    norm_num [IntTy.InRange, IntTy.min, IntTy.max, IntTy.bits, IntTy.signed] at *
    lia

namespace MagnitudeColumn

variable {p s m : List Int} {n w r b c : Int}

theorem open_row (h : MagnitudeRow p s m n w r) (go : r < n) :
    MagnitudeColumn p s m n w r (r*w) 0 :=
  ⟨h.input, h.dim, h.stride, h.size, ⟨h.cursor.1, go⟩, rfl, ⟨by decide, h.cursor.1.trans go.le⟩,
    by simpa using h.filled⟩

theorem limits (h : MagnitudeColumn p s m n w r b c) :
    0 ≤ b ∧ b+w ≤ m.length ∧ (m.length : Int) ≤ 16256 ∧ 0 ≤ n ∧ n ≤ 127 := by
  have dim := h.dim
  have top := h.input.dimension
  have rowBound := ReedSolomon.row_bound h.row_bound.1 h.row_bound.2
  have count := shape_bound (n := n) (by lia) (by lia)
  rw [h.base_eq, h.size, h.stride]
  exact ⟨rowBound.1, rowBound.2, count.2, by lia, by lia⟩

theorem power_bound (h : MagnitudeColumn p s m n w r b c) (go : c < n) :
    1 ≤ p⟦c+1⟧ ∧ p⟦c+1⟧ ≤ 255 ∧
      0 ≤ (p⟦c+1⟧-1)*(r+1) ∧ (p⟦c+1⟧-1)*(r+1) ≤ 32258 := by
  have lim := h.limits
  obtain ⟨rl,rh⟩ := h.row_bound
  have mem := position_read (p := p) h.cursor.1 (go.trans_eq h.dim)
  have hp := h.input.range _ (mem ▸ List.get_mem p _)
  exact ⟨hp.1, hp.2, mul_nonneg (by lia) (by lia), mul_le_mul (by lia : p⟦c+1⟧-1 ≤ 254)
    (by lia : r+1 ≤ 127) (by lia) (by decide : (0 : Int) ≤ 254)⟩

theorem write_power (h : MagnitudeColumn p s m n w r b c) (go : c < n) {v : Int}
    (power : rs_pow.ensures 2 ((p⟦c+1⟧-1)*(r+1)) v) :
    MagnitudeColumn p s m⟦b+c+1 ↦ v⟧ n w r b (c+1) := by
  have ⟨rlo, rhi⟩ := h.row_bound
  have clo := h.cursor.1
  have count := h.dim
  have bounds := h.power_bound go
  refine ⟨h.input, count, h.stride, by simpa using h.size, h.row_bound, h.base_eq, ⟨by lia, by lia⟩, ?_⟩
  have value : ofInt v = magnitudeEntry p s (r+1) (c+1) := by
    change v = Specs.rs_field_pow 2 _ at power
    rw [power, fieldPow (by decide), ofInt_toInt, ofInt_two, magnitudeEntry, if_neg (by lia),
      Int.toNat_mul (by lia) (by lia)]
  simpa only [Int.add_sub_cancel, Int.add_assoc, h.base_eq, h.stride] using
    matrix_prefix_write (h.stride ▸ h.size) (rlo := by lia) (rhi := by lia)
      (jlo := by lia) (jhi := by lia) value h.filled

theorem finish_row (h : MagnitudeColumn p s m n w r b c) (done : ¬c < n) :
    MagnitudeRow p s m⟦b+w ↦ s⟦r+1⟧⟧ n w (r+1) := by
  have ⟨rlo, rhi⟩ := h.row_bound
  have count := h.dim
  have last : c = n := by have hi := h.cursor.2; lia
  refine ⟨h.input, count, h.stride, by simpa using h.size, ⟨by lia, by lia⟩, ?_⟩
  have value : ofInt s⟦r+1⟧ = magnitudeEntry p s (r+1) (c+1) := by
    simp [magnitudeEntry, last, count]
  apply matrix_prefix_next (show n+1 < c+1+1 by lia)
  simpa only [Int.add_sub_cancel, h.base_eq, h.stride, last] using
    matrix_prefix_write (h.stride ▸ h.size) (rlo := by lia) (rhi := by lia)
      (jlo := by lia) (jhi := by lia) value h.filled

end MagnitudeColumn

private theorem row_result {p s m : List Int} {n w r : Int} (h : MagnitudeRow p s m n w r)
    (done : ¬r < n) : MagnitudeMatrixResult p s m := by
  have count := h.dim
  have width := h.stride
  have endrow : r = n := by have bound := h.cursor.2; lia
  refine ⟨?_, ?_⟩
  · have size := h.size
    rw [width,count] at size
    exact_mod_cast size
  · simpa only [endrow, count] using h.filled

theorem rs_vandermonde_matrix.proof : rs_vandermonde_matrix.Obligations := by
  vjl_vc
  case «rs_vandermonde_matrix.entry.inv.loop1» =>
    refine ⟨‹_›, rfl, rfl, ?_, ⟨by decide, Int.natCast_nonneg _⟩, ?_⟩
    · rw [List.length_replicate, Int.toNat_of_nonneg (by positivity)]
    · intro r j rlo _ jlo _ early
      rcases early with h | ⟨_,h⟩ <;> lia
  case «rs_vandermonde_matrix.loop1.inv.loop2» => exact MagnitudeColumn.open_row ‹_› ‹_›
  case «rs_vandermonde_matrix.loop1.overflow.mul(row,width)» =>
    have h := ‹MagnitudeRow ..›
    have nd : 0 ≤ n := h.cursor.1.trans h.cursor.2
    have top : n ≤ 127 := by rw [h.dim]; exact_mod_cast h.input.dimension
    have shape := shape_bound nd top
    have cell := row_bound h.cursor.1 ‹row < n›
    change IntTy.i64.InRange (row*width)
    rw [h.stride]
    norm_num [IntTy.InRange, IntTy.min, IntTy.max, IntTy.bits, IntTy.signed]
    exact ⟨by lia, by lia⟩
  case «rs_vandermonde_matrix.loop1.post(matrix)» => exact row_result ‹_› ‹_›
  case «rs_vandermonde_matrix.loop2.inv.loop2» => exact MagnitudeColumn.write_power ‹_› ‹_› ‹_›
  case «rs_vandermonde_matrix.loop2.inv.loop1» => exact MagnitudeColumn.finish_row ‹_› ‹_›
  case «rs_vandermonde_matrix.loop1.measure.loop2» =>
    exact Measure.lt_of_lt_after [0] (by lia : (n-row-1).toNat < (n-row).toNat)
  case «rs_vandermonde_matrix.loop2.measure.loop2» =>
    exact Measure.lt_of_lt_after [0, (n-row-1).toNat] (by lia : (n-(col+1)+1).toNat < (n-col+1).toNat)
  case «rs_vandermonde_matrix.loop2.measure.loop1» =>
    have hi := (‹MagnitudeColumn ..›).cursor.2
    rw [show n-(row+1) = n-row-1 by ring]
    exact Measure.lt_of_lt_after [0, (n-row-1).toNat] (by lia : 0 < (n-col+1).toNat)
  all_goals try vjl_close2
  all_goals
    have input := ‹MatrixInput positions syndromes›
    have bound := shape_bound (Int.natCast_nonneg positions.length) (show (positions.length : Int) ≤ 127 by exact_mod_cast input.dimension)
    try have limits := MagnitudeColumn.limits ‹MagnitudeColumn ..›
    try have plim := MagnitudeColumn.power_bound (h := ‹MagnitudeColumn ..›) (go := ‹col < n›)
    try have ci := (‹MagnitudeColumn ..›).cursor
    try have ri := (‹MagnitudeColumn ..›).row_bound
    try have di := (‹MagnitudeColumn ..›).dim
    try have wi := (‹MagnitudeColumn ..›).stride
    have sizes := input.symbols
    unfold Obl
    norm_num [rs_pow.requires, IntTy.InRange, IntTy.min, IntTy.max, IntTy.bits, IntTy.signed] at *
    lia

end ReedSolomon
