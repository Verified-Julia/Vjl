/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.PolynomialExecution

open Polynomial Vjl Vjl.Logic

noncomputable section

namespace ReedSolomon

private theorem polynomial_neg (p : GF256[X]) : -p = p := by
  apply Polynomial.ext
  intro i
  simp

private theorem inverse_summary {a z : Int} (ha : IntTy.u8.InRange a) (h : rs_inv.ensures a z) :
    z = toInt (ofInt a)⁻¹ := by
  change z = Specs.rs_field_pow a 254 at h
  rw [h, fieldPow ha, gf_inv_eq_pow]
  rfl

private theorem quotient_summary {a b inv q : Int} (ha : IntTy.u8.InRange a)
    (hb : IntTy.u8.InRange b) (hi : rs_inv.ensures b inv) (hm : rs_mul.ensures a inv q) :
    ofInt q = ofInt a / ofInt b := by
  change q = Specs.rs_field_mul a inv at hm
  rw [hm, inverse_summary hb hi, fieldMul ha (toInt_fits _), ofInt_toInt, ofInt_toInt, div_eq_mul_inv]

private theorem represent_bm {s : GF256[X]} {n l : ℕ} {a b : KeyPair GF256} {den : GF256}
    (h : BMInvariant s n l a b den) {c back : GF256[X]}
    (current : a.locator = c) (previous : b.locator = back) :
    ∃ u v, BMInvariant s n l ⟨c, u⟩ ⟨back, v⟩ den := by
  rw [← current, ← previous]
  exact ⟨a.evaluator, b.evaluator, h⟩

namespace BMLoop

variable {s prev c : List Int} {n shift l den count : Int}

theorem initial {s : List Int} (input : LocatorInput s) :
    BMLoop s 0 1 0 1 [1] [1] s.length := by
  refine ⟨input, rfl, by decide, by lia, by decide, by decide, by decide, by decide, by decide,
    canonical_one, ?_⟩
  simpa using represent_bm (BMInvariant.initial (bytePolynomial s)) rfl rfl

theorem size (h : BMLoop s n shift l den prev c count) : (c.length : Int) ≤ n + 1 := by
  obtain ⟨u, v, state⟩ := h.state
  have size := canonical_length_le h.canonical state.cur_bounded.1
  have hn := h.index_lo
  have bound := h.span_hi
  lia

private theorem shift_eq (p : GF256[X]) {m : Int} (hm : 0 ≤ m) :
    X * (X ^ m.toNat * p) = X ^ (m + 1).toNat * p := by
  rw [show (m+1).toNat = m.toNat+1 by lia, pow_succ', mul_assoc]

theorem zero_step (h : BMLoop s n shift l den prev c count) (go : n < count)
    (zero : (bytePolynomial c * bytePolynomial s).coeff n.toNat = 0) :
    BMLoop s (n+1) (shift+1) l den prev c count := by
  obtain ⟨u, v, state⟩ := h.state
  have hn := h.index_lo
  have hs := h.shift_lo
  have ceil := h.shift_hi
  have span_hi := h.span_hi
  have ps := h.previous_size
  refine ⟨h.input, h.count_eq, by lia, by lia, h.span_lo, by lia, by lia, by lia, by lia, h.canonical, ?_⟩
  rw [show (n+1).toNat = n.toNat+1 by lia]
  apply represent_bm (state.zero_discrepancy (state.discrepancy.trans zero)) rfl
  exact shift_eq _ (by lia)

private theorem corrected_locator {d scale : Int} {out : List Int} {u v : GF256[X]}
    (state : BMInvariant (bytePolynomial s) n.toNat l.toNat
      ⟨bytePolynomial c, u⟩ ⟨X ^ shift.toNat * bytePolynomial prev, v⟩ (ofInt den))
    (hd : ofInt d = (bytePolynomial c * bytePolynomial s).coeff n.toNat)
    (hs : ofInt scale = ofInt d / ofInt den) (out_eq : AxpyResult c prev scale shift out) :
    ((⟨bytePolynomial c, u⟩ : KeyPair GF256).reduce ⟨X ^ shift.toNat * bytePolynomial prev, v⟩
      (C (((⟨bytePolynomial c, u⟩ : KeyPair GF256).residual (bytePolynomial s)).coeff n.toNat / ofInt den))).locator =
      bytePolynomial out := by
  rw [out_eq.value]
  simp only [KeyPair.reduce, state.discrepancy, ← hd, ← hs, polyAxpy, sub_eq_add_neg, polynomial_neg, mul_assoc]

theorem update_step (h : BMLoop s n shift l den prev c count) (go : n < count)
    {d scale : Int} {out : List Int}
    (hd : ofInt d = (bytePolynomial c * bytePolynomial s).coeff n.toNat)
    (hs : ofInt scale = ofInt d / ofInt den) (out_eq : AxpyResult c prev scale shift out)
    (long : ¬2*l ≤ n) : BMLoop s (n+1) (shift+1) l den prev out count := by
  obtain ⟨u, v, state⟩ := h.state
  have hn := h.index_lo
  have ls := h.span_lo
  have sh := h.shift_lo
  have ceil := h.shift_hi
  have span_hi := h.span_hi
  have ps := h.previous_size
  refine ⟨h.input, h.count_eq, by lia, by lia, ls, by lia, by lia, by lia, by lia, out_eq.normalized, ?_⟩
  rw [show (n+1).toNat = n.toNat+1 by lia]
  apply represent_bm (state.update (by lia)) (corrected_locator state hd hs out_eq)
  exact shift_eq _ (by lia)

theorem increase_step (h : BMLoop s n shift l den prev c count) (go : n < count)
    {d scale : Int} {out : List Int}
    (hd : ofInt d = (bytePolynomial c * bytePolynomial s).coeff n.toNat) (dn : ofInt d ≠ 0)
    (hs : ofInt scale = ofInt d / ofInt den) (out_eq : AxpyResult c prev scale shift out)
    (short : 2*l ≤ n) : BMLoop s (n+1) 1 (n+1-l) d c out count := by
  obtain ⟨u, v, state⟩ := h.state
  have hn := h.index_lo
  have ls := h.span_lo
  have span_hi := h.span_hi
  have ps := h.size
  refine ⟨h.input, h.count_eq, by lia, by lia, by lia, by lia, by decide, by lia, by lia, out_eq.normalized, ?_⟩
  rw [show (n+1).toNat = n.toNat+1 by lia, show (n+1-l).toNat = n.toNat+1-l.toNat by lia]
  have disc := state.discrepancy.trans hd.symm
  have inc := state.increase (by lia) (disc ▸ dn)
  rw [← disc]
  apply represent_bm inc (corrected_locator state hd hs out_eq)
  simp [KeyPair.scale]

theorem result (h : BMLoop s n shift l den prev c count) (done : ¬n < count) : LocatorResult s c := by
  have hi := h.index_hi
  have heq := h.count_eq
  have index : n.toNat = s.length := by lia
  have size := h.size
  refine ⟨h.canonical, by lia, ?_⟩
  intro k answer sol enough
  obtain ⟨u, v, state⟩ := h.state
  rw [index] at state
  exact state.finish sol enough

end BMLoop

theorem rs_bm_locator.proof : rs_bm_locator.Obligations := by
  vjl_vc
  case «rs_bm_locator.entry.inv.loop1» => exact BMLoop.initial ‹_›
  case «rs_bm_locator.loop1.inv.loop1» =>
    have ratio := quotient_summary (hm := ‹rs_mul.ensures _ _ _›)
      (hi := ‹rs_inv.ensures previous_discrepancy _›) (by assumption) (by assumption)
    apply BMLoop.increase_step ‹_› ‹_› ‹_› _ ratio ‹_› ‹_›
    intro eq
    exact ‹_ ≠ (0 : Int)› ((ofInt_inj ‹_› (show IntTy.u8.InRange 0 by decide)).mp eq)
  case «rs_bm_locator.loop1.inv.loop1.2» =>
    have ratio := quotient_summary (hm := ‹rs_mul.ensures _ _ _›)
      (hi := ‹rs_inv.ensures previous_discrepancy _›) (by assumption) (by assumption)
    exact BMLoop.update_step ‹_› ‹_› ‹_› ratio ‹_› ‹_›
  case «rs_bm_locator.loop1.inv.loop1.3» =>
    have hd := ‹ofInt _ = (bytePolynomial locator * bytePolynomial syndromes).coeff n.toNat›
    apply BMLoop.zero_step ‹_› ‹_›
    rw [← hd]
    exact (congrArg ofInt (not_not.mp ‹_›)).trans ofInt_zero
  case «rs_bm_locator.loop1.post(locator)» => exact BMLoop.result ‹_› ‹_›
  all_goals try vjl_close2
  all_goals
    have locsize := BMLoop.size ‹BMLoop ..›
    vjl_unfold
    try vjl_close2
  all_goals
    have small := (‹LocatorInput syndromes›).1
    simp only [IntTy.InRange, IntTy.min, IntTy.max, IntTy.bits, IntTy.signed] at *
    lia

namespace EuclidLoop

variable {s c u r a : List Int} {t : Int}

private theorem half_count (s : List Int) (input : LocatorInput s) :
    s.length = 2 * ((s.length : Int).tdiv 2).toNat := by
  have even := input.2
  have split := Nat.mod_add_div s.length 2
  rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast (show s.length = 2 * (s.length / 2) by lia)

theorem zero_radius (s : List Int) (input : LocatorInput s) (zero : (s.length : Int).tdiv 2 = 0) :
    LocatorResult s [1] := by
  have count := half_count s input
  rw [zero] at count
  refine ⟨canonical_one, by simp, ?_⟩
  intro k answer sol enough
  have small : k = 0 := by simp at count; lia
  have const := eq_C_of_natDegree_eq_zero (sol.degree.trans small)
  rw [bytePolynomial_one, const, sol.normalized, C_1]

theorem initial {s upper : List Int} {d : Int} (input : LocatorInput s)
    (pos : ¬(s.length : Int).tdiv 2 = 0) (ac : Canonical upper)
    (power : bytePolynomial upper = C (ofInt 1) * X ^ (s.length : Int).toNat)
    (dd : DegreeResult s d) :
    EuclidLoop s [1] [] (slice s 1 (max (d + 1) 0)) upper ((s.length : Int).tdiv 2) := by
  have hn := half_count s input
  have hr : 0 < (s.length : Int).tdiv 2 := by
    rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)] at *
    lia
  have lo := dd.lower
  have cut : slice s 1 (max (d + 1) 0) = s.take (d + 1).toNat := by
    simp [slice, max_eq_left (show 0 ≤ d+1 by lia)]
  rw [cut]
  have p : bytePolynomial upper = X ^ s.length := by simpa using power
  have ne : upper ≠ [] := by
    intro eq
    rw [eq, bytePolynomial_nil] at p
    exact (pow_ne_zero _ X_ne_zero) p.symm
  refine ⟨input, hr, hn, ne, canonical_one, canonical_nil, dd.normalized, ac, ?_⟩
  simpa only [bytePair, bytePolynomial_nil, bytePolynomial_one, p, dd.value] using
    (EuclidInvariant.initial (s := bytePolynomial s) (n := s.length)
      (t := ((s.length : Int).tdiv 2).toNat) (by lia) (natDegree_le_of_degree_le (bytePolynomial_degree_lt _).le))

theorem lengths (h : EuclidLoop s c u r a t) :
    a.length ≤ s.length + 1 ∧ r.length ≤ a.length ∧ u.length ≤ s.length + 1 ∧ c.length ≤ s.length + 1 := by
  have big := canonical_degree h.ac h.upper_nonempty
  have hu := h.state.upper_bound
  have hl := h.state.lower_bound
  have hd := h.state.descending
  simp only [bytePair] at *
  exact ⟨by lia, (canonical_length_le h.rc hd).trans big.le,
    canonical_length_le h.uc (by lia), canonical_length_le h.lc (by lia)⟩

private theorem last_read {p : List Int} (canon : Canonical p) (ne : p ≠ []) :
    ofInt p⟦(p.length : Int)⟧ = (bytePolynomial p).leadingCoeff := by
  rw [canonical_leadingCoeff canon ne]
  unfold idx
  rw [show ((p.length : Int) - 1).toNat = p.length - 1 by lia]
  rfl

private theorem nonzero_polynomial {p : List Int} (canon : Canonical p) (ne : p ≠ []) :
    bytePolynomial p ≠ 0 := by
  intro z
  apply ne
  exact List.length_eq_zero_iff.mp (by simpa [Canonical, z] using canon)

private theorem length_lt_of_degree_lt {p q : List Int} (hp : Canonical p) (hq : Canonical q)
    (hn : q ≠ []) (lt : (bytePolynomial p).degree < (bytePolynomial q).degree) :
    p.length < q.length := by
  by_cases z : p = []
  · simpa [z] using List.length_pos_iff.mpr hn
  have pd := canonical_degree hp z
  have qd := canonical_degree hq hn
  rw [degree_eq_natDegree (nonzero_polynomial hp z), degree_eq_natDegree (nonzero_polynomial hq hn)] at lt
  have lt' := WithBot.coe_lt_coe.mp lt
  lia

private theorem degree_le_of_length_le {p q : List Int} (hp : Canonical p) (hq : Canonical q)
    (qn : q ≠ []) (le : p.length ≤ q.length) : (bytePolynomial p).natDegree ≤ (bytePolynomial q).natDegree := by
  by_cases z : p = []
  · simp [z]
  have pd := canonical_degree hp z
  have qd := canonical_degree hq qn
  lia

private theorem leading_reduction (h : EuclidLoop s c u r a t) (go : t < r.length)
    {scale : Int} {next nextLoc : List Int} (ratio : ofInt scale = ofInt a⟦(a.length : Int)⟧ / ofInt r⟦(r.length : Int)⟧)
    (rr : AxpyResult a r scale ((a.length : Int) - r.length) next)
    (ll : AxpyResult u c scale ((a.length : Int) - r.length) nextLoc) :
    bytePair nextLoc next = (bytePair u a).reduce (bytePair c r)
      (EuclidInvariant.leadingTerm (bytePolynomial a) (bytePolynomial r)) := by
  have pos := h.radius_pos
  have rn : r ≠ [] := fun z => by simp [z] at go; lia
  have ad := canonical_degree h.ac h.upper_nonempty
  have rd := canonical_degree h.rc rn
  have sh : ((a.length : Int) - r.length).toNat = (bytePolynomial a).natDegree - (bytePolynomial r).natDegree := by lia
  rw [last_read h.ac h.upper_nonempty, last_read h.rc rn] at ratio
  simp only [bytePair, KeyPair.reduce, ll.value, rr.value, polyAxpy, sh, ratio, EuclidInvariant.leadingTerm]
  simp only [sub_eq_add_neg, polynomial_neg]

theorem step (h : EuclidLoop s c u r a t) (go : t < r.length) {inv scale : Int} {next nextLoc : List Int}
    (af : ∀ x ∈ a, IntTy.u8.InRange x) (rf : ∀ x ∈ r, IntTy.u8.InRange x)
    (hi : rs_inv.ensures r⟦(r.length : Int)⟧ inv) (hm : rs_mul.ensures a⟦(a.length : Int)⟧ inv scale)
    (rr : AxpyResult a r scale ((a.length : Int) - r.length) next)
    (ll : AxpyResult u c scale ((a.length : Int) - r.length) nextLoc) :
    next.length < a.length ∧
      (next.length < r.length → EuclidLoop s nextLoc c next r t) ∧
      (r.length ≤ next.length → EuclidLoop s c nextLoc r next t) := by
  have rf' := readByte_fits rf (r.length : Int)
  have af' := readByte_fits af (a.length : Int)
  have eq := leading_reduction h go (quotient_summary af' rf' hi hm) rr ll
  have pos := h.radius_pos
  have rn : r ≠ [] := fun z => by simp [z] at go; lia
  have rd := canonical_degree h.rc rn
  have ongoing : t.toNat ≤ (bytePolynomial r).natDegree := by lia
  have drop := EuclidInvariant.cancel_degree (nonzero_polynomial h.ac h.upper_nonempty)
    (nonzero_polynomial h.rc rn) h.state.descending
  have neweval := congrArg KeyPair.evaluator eq
  simp only [bytePair, KeyPair.reduce] at neweval
  rw [← neweval] at drop
  have shorter := length_lt_of_degree_lt rr.normalized h.ac h.upper_nonempty drop
  refine ⟨shorter, ?_, ?_⟩
  · intro switch
    refine ⟨h.input, pos, h.count_eq, rn, ll.normalized, h.lc, rr.normalized, h.rc, ?_⟩
    rw [eq]
    apply h.state.exchange ongoing
    simp only [bytePair, KeyPair.reduce] at *
    rw [← neweval]
    exact degree_le_of_length_le rr.normalized h.rc rn switch.le
  · intro stay
    have nn : next ≠ [] := fun z => by simp [z] at stay; exact rn stay
    refine ⟨h.input, pos, h.count_eq, nn, h.lc, ll.normalized, h.rc, rr.normalized, ?_⟩
    rw [eq]
    apply h.state.reduce_upper ongoing
    · simp only [bytePair, KeyPair.reduce] at *
      rw [← neweval]
      exact degree_le_of_length_le rr.normalized h.ac h.upper_nonempty shorter.le
    · simp only [bytePair, KeyPair.reduce] at *
      rw [← neweval]
      exact degree_le_of_length_le h.rc rr.normalized nn stay

private theorem normalized_solution (h : EuclidLoop s c u r a t) (done : ¬t < r.length)
    {k : ℕ} {answer : KeyPair GF256} (sol : LocatorSolution (bytePolynomial s) s.length k answer)
    (small : 2 * k ≤ s.length) :
    ofInt c⟦1⟧ ≠ 0 ∧ C (ofInt c⟦1⟧)⁻¹ * bytePolynomial c = answer.locator := by
  have pos := h.radius_pos
  have count := h.count_eq
  have bound : r.length ≤ t.toNat := by lia
  have finished := (bytePolynomial_degree_lt r).trans_le (WithBot.coe_le_coe.mpr bound)
  have state := h.state
  rw [count] at sol state
  have result := state.finish sol (by lia) finished
  simpa [bytePair, bytePolynomial_coeff, idx] using result

theorem failure (h : EuclidLoop s c u r a t) (done : ¬t < r.length) (zero : ofInt c⟦1⟧ = 0) :
    LocatorResult s [] := by
  refine ⟨canonical_nil, by simp, ?_⟩
  intro k answer sol small
  exact False.elim ((normalized_solution h done sol small).1 zero)

theorem result (h : EuclidLoop s c u r a t) (done : ¬t < r.length) {inv : Int} {out : List Int}
    (cf : IntTy.u8.InRange c⟦1⟧) (hi : rs_inv.ensures c⟦1⟧ inv) (rout : AxpyResult [] c inv 0 out) :
    LocatorResult s out := by
  have size := h.lengths.2.2.2
  have ol := rout.size
  simp only [List.length_nil, Nat.cast_zero, zero_add, max_eq_right (Int.natCast_nonneg _)] at ol
  refine ⟨rout.normalized, by lia, ?_⟩
  intro k ans sol enough
  have norm := (normalized_solution h done sol enough).2
  simpa [rout.value, polyAxpy, inverse_summary cf hi] using norm

end EuclidLoop

theorem rs_sugiyama_locator.proof : rs_sugiyama_locator.Obligations := by
  vjl_vc
  case «rs_sugiyama_locator.entry.post(1)» => exact EuclidLoop.zero_radius _ ‹_› ‹_›
  case «rs_sugiyama_locator.entry.inv.loop1» => exact EuclidLoop.initial ‹_› ‹_› ‹_› ‹_› ‹_›
  case «rs_sugiyama_locator.entry.pre.rs_poly_monomial» =>
    have bound := (‹LocatorInput syndromes›).1
    exact ⟨Int.natCast_nonneg _, by lia⟩
  case «rs_sugiyama_locator.entry.unsupported()» =>
    have limit := (‹LocatorInput syndromes›).1
    have hi := (‹DegreeResult syndromes res›).upper
    have lo := (‹DegreeResult syndromes res›).lower
    apply ‹¬_›
    norm_num [IntTy.max, IntTy.signed, IntTy.bits, max_eq_left (show 0 ≤ res+1 by lia)]
    lia
  case «rs_sugiyama_locator.loop1.inv.loop1» | «rs_sugiyama_locator.loop1.inv.loop1.2» |
      «rs_sugiyama_locator.loop1.measure.loop1» | «rs_sugiyama_locator.loop1.measure.loop1.2» =>
    have next := EuclidLoop.step (h := ‹EuclidLoop ..›) (go := ‹radius < (remainder.length : Int)›)
      (rr := ‹AxpyResult upper remainder _ _ _›) (ll := ‹AxpyResult upper_locator locator _ _ _›)
      (af := ‹_›) (rf := ‹_›) (hi := ‹rs_inv.ensures _ _›) (hm := ‹rs_mul.ensures _ _ _›)
    have drop := next.1
    first | exact next.2.1 (by lia) | exact next.2.2 (by lia) |
      exact Measure.lt_of_lt_after [] (by lia)
  case «rs_sugiyama_locator.loop1.post()» =>
    apply EuclidLoop.failure ‹_› ‹_›
    have empty := List.length_eq_zero_iff.mp ‹locator.length = 0›
    simp [empty, idx]
  case «rs_sugiyama_locator.loop1.post().2» =>
    exact EuclidLoop.failure ‹_› ‹_› (by rw [‹locator⟦1⟧ = 0›, ofInt_zero])
  case «rs_sugiyama_locator.loop1.post(res)» =>
    exact EuclidLoop.result ‹_› ‹_› (readByte_fits ‹_› _) ‹_› ‹_›
  case «rs_sugiyama_locator.loop1.pre.rs_inv» | «rs_sugiyama_locator.loop1.pre.rs_inv.2» |
      «rs_sugiyama_locator.loop1.pre.rs_mul» => exact True.intro
  all_goals try vjl_close2
  all_goals
    have nonempty := List.length_pos_iff.mpr (EuclidLoop.upper_nonempty ‹EuclidLoop ..›)
    obtain ⟨upper_size, descending, upper_locator_size, locator_size⟩ := EuclidLoop.lengths ‹EuclidLoop ..›
    have positive := EuclidLoop.radius_pos ‹EuclidLoop ..›
    have word_limit := (‹LocatorInput syndromes›).1
    vjl_close2

end ReedSolomon
