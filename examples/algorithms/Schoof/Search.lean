/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Schoof.Semantics
import NumberTheory.Frobenius
import NumberTheory.Separability
import NumberTheory.CharacteristicEquation

open Schoof.Specs renaming curve_point → specCurvePoint
open Vjl Vjl.Logic Vjl.PrimeFieldPolynomials Vjl.PrimeResidues Polynomial
open WeierstrassCurve Affine
namespace Schoof

section Transport

variable {K : Type*} [Field K] [DecidableEq K]

noncomputable def transport {W W' : Affine K} (e : W = W') : W.Point ≃+ W'.Point :=
  e ▸ AddEquiv.refl W.Point

theorem transport_some {W W' : Affine K} (e : W = W') {x y : K} (h : W.Nonsingular x y)
    (h' : W'.Nonsingular x y) : transport e (Point.some x y h) = Point.some x y h' := by
  subst e
  rfl

theorem transport_symm_some {W W' : Affine K} (e : W = W') {x y : K} (h : W.Nonsingular x y)
    (h' : W'.Nonsingular x y) : (transport e).symm (Point.some x y h') = Point.some x y h := by
  subst e
  rfl

end Transport

section Rational

variable {q : ℕ} [Fact q.Prime] {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod q) K] {A B : ZMod q}
  {α β : K}

omit [DecidableEq K] in
theorem curve_eq (first : α = algebraMap (ZMod q) K A) (second : β = algebraMap (ZMod q) K B) :
    curve α β = ((curve A B)⁄K) := by
  subst first second
  ext <;> simp [curve, WeierstrassCurve.baseChange, WeierstrassCurve.map]

noncomputable def frobeniusOn (e : curve α β = ((curve A B)⁄K)) : (curve α β).Point →+ (curve α β).Point :=
  ((transport e).symm.toAddMonoidHom.comp (Vjl.Frobenius.frobenius (curve A B) K)).comp
    (transport e).toAddMonoidHom

theorem frobeniusOn_apply (e : curve α β = ((curve A B)⁄K)) (P : (curve α β).Point) :
    frobeniusOn e P = (transport e).symm (Vjl.Frobenius.frobenius (curve A B) K (transport e P)) :=
  rfl

theorem frobeniusOn_injective (e : curve α β = ((curve A B)⁄K)) : Function.Injective (frobeniusOn e) := by
  intro P Q same
  simp only [frobeniusOn_apply] at same
  exact (transport e).injective
    (Vjl.Frobenius.frobenius_injective _ K ((transport e).symm.injective same))

theorem frobeniusOn_some (e : curve α β = ((curve A B)⁄K)) {x y : K} (h : (curve α β).Nonsingular x y)
    (h' : (curve α β).Nonsingular (x ^ q) (y ^ q)) :
    frobeniusOn e (Point.some x y h) = Point.some (x ^ q) (y ^ q) h' := by
  have moved : ((curve A B)⁄K).toAffine.Nonsingular x y := by
    rw [← e]
    exact h
  rw [frobeniusOn_apply, transport_some e h moved]
  obtain ⟨h'', image⟩ := Vjl.Frobenius.frobenius_some (curve A B) K moved
  rw [image, transport_symm_some e h' h'']

theorem frobeniusOn_characteristic (e : curve α β = ((curve A B)⁄K)) {trace : ℤ}
    (characteristic : ∀ P : ((curve A B)⁄K).toAffine.Point,
      2 • (Vjl.Frobenius.frobenius (curve A B) K (Vjl.Frobenius.frobenius (curve A B) K P) -
        trace • Vjl.Frobenius.frobenius (curve A B) K P + (q : ℤ) • P) = 0)
    (P : (curve α β).Point) :
    2 • (frobeniusOn e (frobeniusOn e P) - trace • frobeniusOn e P + (q : ℤ) • P) = 0 := by
  have step := congrArg (transport e).symm (characteristic (transport e P))
  rw [map_nsmul, map_add, map_sub, map_zsmul, map_zsmul, map_zero, AddEquiv.symm_apply_apply] at step
  simp only [frobeniusOn_apply, AddEquiv.apply_symm_apply]
  exact step

noncomputable def frobeniusTrace (A B : ZMod q) : ℤ :=
  (q : ℤ) + 1 - Nat.card (curve A B).Point

theorem frobenius_double [IsAlgClosed K] [(curve A B).IsElliptic] {m : ℕ} (half : q = 2 * m + 1)
    (P : ((curve A B)⁄K).toAffine.Point) :
    2 • (Vjl.Frobenius.frobenius (curve A B) K (Vjl.Frobenius.frobenius (curve A B) K P) -
      frobeniusTrace A B • Vjl.Frobenius.frobenius (curve A B) K P + (q : ℤ) • P) = 0 := by
  unfold frobeniusTrace
  have : CharP K q := charP_of_injective_algebraMap (algebraMap (ZMod q) K).injective q
  have elliptic : (Vjl.Twist.short A B).IsElliptic := inferInstanceAs (curve A B).IsElliptic
  have e : curve (algebraMap (ZMod q) K A) (algebraMap (ZMod q) K B) = ((curve A B)⁄K) := curve_eq rfl rfl
  have scaling := Vjl.Characteristic.frobenius_scaling A B (algebraMap (ZMod q) K)
  have same : ∀ Q : (curve (algebraMap (ZMod q) K A) (algebraMap (ZMod q) K B)).Point,
      scaling.map Q = frobeniusOn e Q := by
    rintro (_ | ⟨x, y, h⟩)
    · exact (map_zero scaling.map).trans (map_zero (frobeniusOn e)).symm
    · have image := scaling.nonsingular h
      simp only [frobenius_def, one_pow, div_one] at image
      rw [frobeniusOn_some e h image]
      change Point.some _ _ (scaling.nonsingular h) = _
      simp only [frobenius_def, one_pow, div_one]
      rfl
  have key := Vjl.Characteristic.characteristic_two A B (algebraMap (ZMod q) K) half ((transport e).symm P)
  rw [Vjl.Characteristic.trace_eq A B half] at key
  have curved : 2 • (frobeniusOn e (frobeniusOn e ((transport e).symm P)) -
      ((q : ℤ) + 1 - Nat.card (curve A B).Point) • frobeniusOn e ((transport e).symm P) +
        (q : ℤ) • (transport e).symm P) = 0 := by
    rw [← same, ← same]
    exact key
  have moved := congrArg (transport e) curved
  simp only [map_nsmul, map_add, map_sub, map_zsmul, map_zero, frobeniusOn_apply,
    AddEquiv.apply_symm_apply] at moved
  exact moved

end Rational

section Evaluations

variable {q : ℕ} [Fact q.Prime] {K : Type} [Field K] [Algebra (ZMod q) K] [IsAlgClosed K] {h : (ZMod q)[X]}

theorem zero_of_evaluations (separable : h.Separable) {d : AdjoinRoot h}
    (vanish : ∀ ev : AdjoinRoot h →+* K, ev d = 0) : d = 0 := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective d
  rw [AdjoinRoot.mk_eq_zero]
  refine Vjl.DivisionPolynomials.dvd_of_vanishing (L := K) separable fun r root => ?_
  rw [aeval_def] at root ⊢
  have value := vanish (AdjoinRoot.lift (algebraMap (ZMod q) K) r root)
  rwa [AdjoinRoot.lift_mk] at value

theorem unit_of_evaluations {d : AdjoinRoot h} (nonvanish : ∀ ev : AdjoinRoot h →+* K, ev d ≠ 0) :
    IsUnit d := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective d
  have coprime : IsCoprime h f := by
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed (ZMod q) K]
    intro r
    by_cases root : aeval r h = 0
    · right
      rw [aeval_def] at root ⊢
      have value := nonvanish (AdjoinRoot.lift (algebraMap (ZMod q) K) r root)
      rwa [AdjoinRoot.lift_mk] at value
    · exact Or.inl root
  obtain ⟨u, v, combination⟩ := coprime
  refine IsUnit.of_mul_eq_one (AdjoinRoot.mk h v) ?_
  have mapped := congrArg (AdjoinRoot.mk h) combination
  rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_one] at mapped
  rw [mul_comm]
  exact mapped

end Evaluations

section Search

variable {q : ℕ} [Fact q.Prime] {F R : Int} {g a b c x u z v w t : List Int} {K : Type} [Field K]
  [DecidableEq K] [Algebra (ZMod q) K] {A B : ZMod q}

structure Constants (q : ℕ) (g a b : List Int) (A B : ZMod q) : Prop where
  first : cls q g a = AdjoinRoot.of (toPoly q g) A
  second : cls q g b = AdjoinRoot.of (toPoly q g) B

omit [DecidableEq K] in
theorem Constants.curve_eq (constants : Constants q g a b A B) (ev : AdjoinRoot (toPoly q g) →+* K) :
    curve (ev (cls q g a)) (ev (cls q g b)) = ((curve A B)⁄K) :=
  Schoof.curve_eq
    (by rw [constants.first]
        exact RingHom.congr_fun (Subsingleton.elim (ev.comp (AdjoinRoot.of _)) (algebraMap (ZMod q) K)) A)
    (by rw [constants.second]
        exact RingHom.congr_fun (Subsingleton.elim (ev.comp (AdjoinRoot.of _)) (algebraMap (ZMod q) K)) B)

noncomputable def Specialization.frobenius (s : Specialization q g a b c K) (constants : Constants q g a b A B) :
    (curve (s.ev (cls q g a)) (s.ev (cls q g b))).Point →+ (curve (s.ev (cls q g a)) (s.ev (cls q g b))).Point :=
  frobeniusOn (constants.curve_eq s.ev)

omit [Fact q.Prime] [Algebra (ZMod q) K] [DecidableEq K] in
theorem Specialization.point_false (s : Specialization q g a b c K) (x u : List Int) : s.point false x u = 0 := by
  have := s.elliptic
  exact image_false _ _

omit [Algebra (ZMod q) K] [DecidableEq K] in
theorem Specialization.point_some (s : Specialization q g a b c K) (modulus : Modulus q F R g)
    (member_a : Member q F R g a) (member_b : Member q F R g b) (member_c : Member q F R g c)
    (holds : specCurvePoint ((q : Int) :: F :: R :: g) a b c true x u) :
    ∃ h, s.point true x u = Point.some (s.ev (cls q g x)) (s.ev (cls q g u) * s.root) h := by
  have := s.elliptic
  have equation := image_equation s.square (point_equation modulus member_a member_b member_c holds)
  exact ⟨equation_iff_nonsingular.mp equation, lift_some _⟩

theorem Specialization.point_frobenius (s : Specialization q g a b c K) (constants : Constants q g a b A B)
    (modulus : Modulus q F R g) (member_a : Member q F R g a) (member_b : Member q F R g b)
    (member_c : Member q F R g c) (odd : q ≠ 2)
    (source : specCurvePoint ((q : Int) :: F :: R :: g) a b c true x u)
    (target : specCurvePoint ((q : Int) :: F :: R :: g) a b c true z v)
    (abscissa : cls q g z = cls q g x ^ q)
    (ordinate : cls q g v = cls q g c ^ ((q - 1) / 2) * cls q g u ^ q) :
    s.point true z v = s.frobenius constants (s.point true x u) := by
  obtain ⟨h, first⟩ := s.point_some modulus member_a member_b member_c source
  obtain ⟨h', second⟩ := s.point_some modulus member_a member_b member_c target
  have same_x : s.ev (cls q g z) = s.ev (cls q g x) ^ q := by rw [abscissa, map_pow]
  have exponent : 2 * ((q - 1) / 2) + 1 = q := by
    obtain ⟨m, rfl⟩ := (Fact.out : q.Prime).eq_two_or_odd'.resolve_left odd
    lia
  have power : s.root ^ (2 * ((q - 1) / 2)) * s.root = s.root ^ q := by rw [← pow_succ, exponent]
  have same_y : s.ev (cls q g v) * s.root = (s.ev (cls q g u) * s.root) ^ q := by
    rw [ordinate, map_mul, map_pow, map_pow, ← s.square, ← pow_mul, mul_pow]
    linear_combination s.ev (cls q g u) ^ q * power
  have moved := h'
  rw [same_x, same_y] at moved
  rw [first, second, Specialization.frobenius, frobeniusOn_some _ h moved, Point.some.injEq]
  exact ⟨same_x, same_y⟩

omit [DecidableEq K] in
theorem exists_specialization [IsAlgClosed K] [(curve A B).IsElliptic] (constants : Constants q g a b A B)
    (ev : AdjoinRoot (toPoly q g) →+* K) : ∃ s : Specialization q g a b c K, s.ev = ev := by
  obtain ⟨root, square⟩ := IsAlgClosed.exists_pow_nat_eq (ev (cls q g c)) (show 0 < 2 by decide)
  refine ⟨⟨ev, root, square, ?_⟩, rfl⟩
  rw [constants.curve_eq ev]
  exact inferInstanceAs ((curve A B).map (algebraMap (ZMod q) K)).IsElliptic

omit [DecidableEq K] in
theorem exists_evaluation [IsAlgClosed K] (modulus : Modulus q F R g) :
    Nonempty (AdjoinRoot (toPoly q g) →+* K) := by
  have degree := modulus.canonical.natDegree modulus.nonempty
  have long := modulus.long
  obtain ⟨r, root⟩ := IsAlgClosed.exists_aeval_eq_zero K (toPoly q g)
    (fun zero => by have := natDegree_eq_zero_iff_degree_le_zero.mpr zero.le; lia)
  rw [aeval_def] at root
  exact ⟨AdjoinRoot.lift (algebraMap (ZMod q) K) r root⟩

structure Search (q : ℕ) [Fact q.Prime] (g a b c : List Int) (K : Type) [Field K] [DecidableEq K]
    [Algebra (ZMod q) K] (A B : ZMod q) (F R : Int) (ℓ : ℕ) (x u z v : List Int) (finite : Bool)
    (w t : List Int) : Prop where
  modulus : Modulus q F R g
  member_a : Member q F R g a
  member_b : Member q F R g b
  member_c : Member q F R g c
  unit : IsUnit (cls q g c)
  constants : Constants q g a b A B
  separable : (toPoly q g).Separable
  prime : ℓ.Prime
  odd : Odd ℓ
  generic : specCurvePoint ((q : Int) :: F :: R :: g) a b c true x u
  frobenius : specCurvePoint ((q : Int) :: F :: R :: g) a b c true z v
  target : specCurvePoint ((q : Int) :: F :: R :: g) a b c finite w t
  torsion : ∀ s : Specialization q g a b c K, ℓ • s.point true x u = 0
  image : ∀ s : Specialization q g a b c K, s.point true z v = s.frobenius constants (s.point true x u)
  sum : ∀ s : Specialization q g a b c K, s.point finite w t =
    s.frobenius constants (s.frobenius constants (s.point true x u)) + ((q : ℤ) % ℓ) • s.point true x u

structure Reached (q : ℕ) [Fact q.Prime] (g a b c : List Int) (K : Type) [Field K] [DecidableEq K] (F R : Int)
    (z v : List Int) (k : ℕ) (finite : Bool) (x u : List Int) : Prop where
  point : specCurvePoint ((q : Int) :: F :: R :: g) a b c finite x u
  multiple : ∀ s : Specialization q g a b c K, s.point finite x u = k • s.point true z v

omit [Algebra (ZMod q) K] in
theorem Reached.start (point : specCurvePoint ((q : Int) :: F :: R :: g) a b c false x u) :
    Reached q g a b c K F R z v 0 false x u :=
  ⟨point, fun s => by rw [s.point_false, zero_nsmul]⟩

omit [Algebra (ZMod q) K] in
theorem Reached.step {k : ℕ} {finite result : Bool} {x' u' : List Int} (modulus : Modulus q F R g)
    (member_a : Member q F R g a) (member_b : Member q F R g b) (member_c : Member q F R g c)
    (frobenius : specCurvePoint ((q : Int) :: F :: R :: g) a b c true z v)
    (reached : Reached q g a b c K F R z v k finite x u)
    (value : specCurvePoint ((q : Int) :: F :: R :: g) a b c result x' u')
    (cases : Sum a c finite x u true z v result x' u') :
    Reached q g a b c K F R z v (k + 1) result x' u' :=
  ⟨value, fun s => by
    rw [s.sum modulus member_a member_b member_c reached.point frobenius value cases, reached.multiple s,
      succ_nsmul]⟩

theorem Search.point_eq_iff [IsAlgClosed K] [(curve A B).IsElliptic] {ℓ k : ℕ} {finite finite' : Bool}
    {x' u' : List Int} (search : Search q g a b c K A B F R ℓ x u z v finite w t)
    (reached : Reached q g a b c K F R z v k finite' x' u') {m : ℕ} (half : q = 2 * m + 1)
    (s : Specialization q g a b c K) :
    s.point finite' x' u' = s.point finite w t ↔ (k : ℤ) % ℓ = (frobeniusTrace A B) % ℓ := by
  have modulus := search.modulus
  have torsion := search.torsion s
  have torsion' : ℓ • s.frobenius search.constants (s.point true x u) = 0 := by
    rw [← map_nsmul, torsion, map_zero]
  have current : s.point finite' x' u' = (k : ℤ) • s.frobenius search.constants (s.point true x u) := by
    rw [reached.multiple s, search.image s, natCast_zsmul]
  have double := frobeniusOn_characteristic (search.constants.curve_eq s.ev) (frobenius_double half)
  have equation := Vjl.Frobenius.exact_of_double (s.frobenius search.constants) q (frobeniusTrace A B) double search.odd torsion
  rw [current, search.sum s]
  constructor
  · intro same
    obtain ⟨h, some⟩ := s.point_some modulus search.member_a search.member_b search.member_c search.generic
    have nonzero : s.point true x u ≠ 0 := by
      rw [some]
      exact Point.some_ne_zero h
    exact Vjl.Frobenius.residue_of_search (s.frobenius search.constants) (frobeniusOn_injective _) q (frobeniusTrace A B)
      search.prime nonzero torsion equation same.symm
  · intro same
    rw [Vjl.Frobenius.search_of_characteristic (s.frobenius search.constants) q (frobeniusTrace A B) torsion equation,
      ← same]
    exact Vjl.Frobenius.zsmul_emod torsion' k

theorem Search.hit_iff [IsAlgClosed K] [(curve A B).IsElliptic] {ℓ k : ℕ} {finite finite' : Bool}
    {x' u' : List Int} (search : Search q g a b c K A B F R ℓ x u z v finite w t)
    (reached : Reached q g a b c K F R z v k finite' x' u') {m : ℕ} (half : q = 2 * m + 1) :
    (finite' = finite ∧ (finite' = true → x' = w ∧ u' = t)) ↔ (k : ℤ) % ℓ = (frobeniusTrace A B) % ℓ := by
  have modulus := search.modulus
  obtain ⟨ev₀⟩ := exists_evaluation (K := K) modulus
  have extend := fun ev => exists_specialization (c := c) (K := K) search.constants ev
  have relation := search.point_eq_iff reached half
  constructor
  · rintro ⟨flag, coordinates⟩
    obtain ⟨s, -⟩ := extend ev₀
    refine (relation s).mp ?_
    subst flag
    cases finite' with
    | false => rw [s.point_false, s.point_false]
    | true =>
      obtain ⟨rfl, rfl⟩ := coordinates rfl
      rfl
  · intro same
    have equal : ∀ s : Specialization q g a b c K, s.point finite' x' u' = s.point finite w t :=
      fun s => (relation s).mpr same
    have point := reached.point
    have target := search.target
    have flag : finite' = finite := by
      obtain ⟨s, -⟩ := extend ev₀
      have value := equal s
      cases finite' <;> cases finite
      · rfl
      · obtain ⟨h, some⟩ := s.point_some modulus search.member_a search.member_b search.member_c target
        rw [s.point_false, some] at value
        exact (Point.some_ne_zero h value.symm).elim
      · obtain ⟨h, some⟩ := s.point_some modulus search.member_a search.member_b search.member_c point
        rw [s.point_false, some] at value
        exact (Point.some_ne_zero h value).elim
      · rfl
    subst flag
    refine ⟨rfl, fun flag => ?_⟩
    subst flag
    have coordinates : ∀ ev : AdjoinRoot (toPoly q g) →+* K,
        ev (cls q g x') = ev (cls q g w) ∧ ev (cls q g u') = ev (cls q g t) := by
      intro ev
      obtain ⟨s, rfl⟩ := extend ev
      obtain ⟨h, first⟩ := s.point_some modulus search.member_a search.member_b search.member_c point
      obtain ⟨h', second⟩ := s.point_some modulus search.member_a search.member_b search.member_c target
      have value := equal s
      rw [first, second, Point.some.injEq] at value
      have nonzero : s.root ≠ 0 := by
        intro zero
        have square := s.square
        rw [zero] at square
        exact (search.unit.map s.ev).ne_zero (by simpa using square.symm)
      exact ⟨value.1, mul_right_cancel₀ nonzero value.2⟩
    exact ⟨cls_injective modulus (member_of_coordinate modulus point.1) (member_of_coordinate modulus target.1)
        (sub_eq_zero.mp (zero_of_evaluations (K := K) search.separable fun ev => by
          rw [map_sub, (coordinates ev).1, sub_self])),
      cls_injective modulus (member_of_coordinate modulus point.2.1) (member_of_coordinate modulus target.2.1)
        (sub_eq_zero.mp (zero_of_evaluations (K := K) search.separable fun ev => by
          rw [map_sub, (coordinates ev).2, sub_self]))⟩

theorem Search.found [IsAlgClosed K] [(curve A B).IsElliptic] {ℓ k : ℕ} {finite finite' : Bool}
    {x' u' : List Int} (search : Search q g a b c K A B F R ℓ x u z v finite w t)
    (reached : Reached q g a b c K F R z v k finite' x' u') {m : ℕ} (half : q = 2 * m + 1)
    (bound : (k : ℤ) ≤ (frobeniusTrace A B) % ℓ) (hit : finite' = finite ∧ (finite' = true → x' = w ∧ u' = t)) :
    (k : ℤ) = (frobeniusTrace A B) % ℓ := by
  have same := (search.hit_iff reached half).mp hit
  have positive : (0 : ℤ) < ℓ := by exact_mod_cast search.prime.pos
  have below := Int.emod_lt_of_pos (frobeniusTrace A B) positive
  rw [Int.emod_eq_of_lt (by lia) (by lia)] at same
  exact same

theorem Search.missed [IsAlgClosed K] [(curve A B).IsElliptic] {ℓ k : ℕ} {finite finite' : Bool}
    {x' u' : List Int} (search : Search q g a b c K A B F R ℓ x u z v finite w t)
    (reached : Reached q g a b c K F R z v k finite' x' u') {m : ℕ} (half : q = 2 * m + 1)
    (bound : (k : ℤ) ≤ (frobeniusTrace A B) % ℓ) (miss : ¬(finite' = finite ∧ (finite' = true → x' = w ∧ u' = t))) :
    (k : ℤ) + 1 ≤ (frobeniusTrace A B) % ℓ := by
  have different : (k : ℤ) ≠ (frobeniusTrace A B) % ℓ := fun same =>
    miss ((search.hit_iff reached half).mpr (by rw [same, Int.emod_emod_of_dvd _ dvd_rfl]))
  lia

theorem Search.order {ℓ : ℕ} {finite : Bool} (search : Search q g a b c K A B F R ℓ x u z v finite w t)
    (s : Specialization q g a b c K) (n : ℤ) : n • s.point true z v = 0 ↔ (ℓ : ℤ) ∣ n := by
  obtain ⟨h, some⟩ := s.point_some search.modulus search.member_a search.member_b search.member_c search.generic
  have nonzero : s.point true z v ≠ 0 := by
    rw [search.image s]
    intro zero
    have origin := frobeniusOn_injective (search.constants.curve_eq s.ev)
      (zero.trans (map_zero (frobeniusOn (search.constants.curve_eq s.ev))).symm)
    rw [some] at origin
    exact Point.some_ne_zero h origin
  have torsion : ℓ • s.point true z v = 0 := by
    rw [search.image s, ← map_nsmul, search.torsion s, map_zero]
  have := Fact.mk search.prime
  have order := addOrderOf_eq_prime torsion nonzero
  rw [← addOrderOf_dvd_iff_zsmul_eq_zero, order]

theorem Search.position {ℓ k : ℕ} {finite : Bool} {x' u' : List Int}
    (search : Search q g a b c K A B F R ℓ x u z v finite w t)
    (reached : Reached q g a b c K F R z v k true x' u') (s : Specialization q g a b c K) :
    ((ℓ : ℤ) ∣ k - 1 → s.ev (cls q g x') = s.ev (cls q g z) ∧ s.ev (cls q g u') = s.ev (cls q g v)) ∧
      ((ℓ : ℤ) ∣ k + 1 → s.ev (cls q g x') = s.ev (cls q g z) ∧ s.ev (cls q g u') = -s.ev (cls q g v)) ∧
      (s.ev (cls q g x') = s.ev (cls q g z) → (ℓ : ℤ) ∣ k - 1 ∨ (ℓ : ℤ) ∣ k + 1) ∧
      s.ev (cls q g u') ≠ 0 := by
  obtain ⟨h, first⟩ := s.point_some search.modulus search.member_a search.member_b search.member_c reached.point
  obtain ⟨h', second⟩ :=
    s.point_some search.modulus search.member_a search.member_b search.member_c search.frobenius
  have multiple := reached.multiple s
  have nonzero : s.root ≠ 0 := by
    intro zero
    have square := s.square
    rw [zero] at square
    exact (search.unit.map s.ev).ne_zero (by simpa using square.symm)
  have order := search.order s
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro divides
    have zero := (order _).mpr divides
    rw [sub_smul, one_smul, natCast_zsmul, ← multiple, sub_eq_zero, first, second, Point.some.injEq] at zero
    exact ⟨zero.1, mul_right_cancel₀ nonzero zero.2⟩
  · intro divides
    have zero := (order _).mpr divides
    rw [add_smul, one_smul, natCast_zsmul, ← multiple, add_eq_zero_iff_eq_neg, first, second, Point.neg_some,
      Point.some.injEq] at zero
    refine ⟨zero.1, mul_right_cancel₀ nonzero ?_⟩
    have ordinate := zero.2
    simp only [negY] at ordinate
    linear_combination ordinate
  · intro same
    rcases Y_eq_of_X_eq h.1 h'.1 same with equal | opposite
    · left
      apply (order _).mp
      rw [sub_smul, one_smul, natCast_zsmul, ← multiple, sub_eq_zero, first, second, Point.some.injEq]
      exact ⟨same, equal⟩
    · right
      apply (order _).mp
      rw [add_smul, one_smul, natCast_zsmul, ← multiple, add_eq_zero_iff_eq_neg, first, second, Point.neg_some,
        Point.some.injEq]
      exact ⟨same, opposite⟩
  · intro zero
    have double : (2 : ℤ) • s.point true x' u' = 0 := by
      rw [first, two_zsmul]
      exact Point.add_self_of_Y_eq (by simp [negY, zero])
    rw [multiple, ← natCast_zsmul, smul_smul] at double
    have outside : ¬(ℓ : ℤ) ∣ k := fun divides => by
      have vanishes := (order _).mpr divides
      rw [natCast_zsmul, ← multiple, first] at vanishes
      exact Point.some_ne_zero h vanishes
    rcases (Nat.prime_iff_prime_int.mp search.prime).dvd_or_dvd ((order _).mp double) with two | divides
    · have small : ℓ ∣ 2 := by exact_mod_cast two
      have := Nat.le_of_dvd (by decide) small
      have := search.prime.two_le
      obtain ⟨m, value⟩ := search.odd
      lia
    · exact outside divides

theorem Search.regular [IsAlgClosed K] [(curve A B).IsElliptic] {ℓ k : ℕ} {finite : Bool} {x' u' : List Int}
    (odd : q ≠ 2) (search : Search q g a b c K A B F R ℓ x u z v finite w t)
    (reached : Reached q g a b c K F R z v k true x' u') :
    (cls q g x' - cls q g z = 0 ∨ IsUnit (cls q g x' - cls q g z)) ∧
      (cls q g x' = cls q g z → cls q g u' = cls q g v ∨ cls q g u' = -cls q g v) ∧
      IsUnit (2 * cls q g c * cls q g u') := by
  obtain ⟨ev₀⟩ := exists_evaluation (K := K) search.modulus
  have extend := fun ev => exists_specialization (c := c) (K := K) search.constants ev
  have position := search.position reached
  refine ⟨?_, ?_, ?_⟩
  · by_cases divides : (ℓ : ℤ) ∣ k - 1 ∨ (ℓ : ℤ) ∣ k + 1
    · refine Or.inl (zero_of_evaluations (K := K) search.separable fun ev => ?_)
      obtain ⟨s, rfl⟩ := extend ev
      rw [map_sub, sub_eq_zero]
      rcases divides with first | second
      · exact ((position s).1 first).1
      · exact ((position s).2.1 second).1
    · refine Or.inr (unit_of_evaluations (K := K) fun ev zero => ?_)
      obtain ⟨s, rfl⟩ := extend ev
      rw [map_sub, sub_eq_zero] at zero
      exact divides ((position s).2.2.1 zero)
  · intro same
    obtain ⟨s₀, -⟩ := extend ev₀
    rcases (position s₀).2.2.1 (congrArg s₀.ev same) with first | second
    · refine Or.inl (sub_eq_zero.mp (zero_of_evaluations (K := K) search.separable fun ev => ?_))
      obtain ⟨s, rfl⟩ := extend ev
      rw [map_sub, sub_eq_zero]
      exact ((position s).1 first).2
    · refine Or.inr (eq_neg_iff_add_eq_zero.mpr (zero_of_evaluations (K := K) search.separable fun ev => ?_))
      obtain ⟨s, rfl⟩ := extend ev
      rw [map_add, ((position s).2.1 second).2, neg_add_cancel]
  · refine unit_of_evaluations (K := K) fun ev => ?_
    obtain ⟨s, rfl⟩ := extend ev
    rw [map_mul, map_mul]
    exact mul_ne_zero (mul_ne_zero ((two_unit odd).map s.ev).ne_zero (search.unit.map s.ev).ne_zero)
      (position s).2.2.2

omit [DecidableEq K] in
theorem evaluation_root {h p : (ZMod q)[X]} (divides : h ∣ p) (ev : AdjoinRoot h →+* K) :
    (p.map (algebraMap (ZMod q) K)).eval (ev (AdjoinRoot.root h)) = 0 := by
  obtain ⟨r, rfl⟩ := divides
  have composite : ev.comp (AdjoinRoot.of h) = algebraMap (ZMod q) K := Subsingleton.elim _ _
  have vanishes : h.eval₂ (algebraMap (ZMod q) K) (ev (AdjoinRoot.root h)) = 0 := by
    rw [← composite, ← hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
  rw [eval_map, eval₂_mul, vanishes, zero_mul]

theorem Specialization.torsion (s : Specialization q g a b c K) (constants : Constants q g a b A B)
    (modulus : Modulus q F R g) (member_a : Member q F R g a) (member_b : Member q F R g b)
    (member_c : Member q F R g c) {ℓ : ℕ} (odd : Odd ℓ)
    (generic : specCurvePoint ((q : Int) :: F :: R :: g) a b c true x u)
    (abscissa : cls q g x = AdjoinRoot.root (toPoly q g))
    (divides : toPoly q g ∣ (curve A B).preΨ ℓ) : ℓ • s.point true x u = 0 := by
  obtain ⟨h, some⟩ := s.point_some modulus member_a member_b member_c generic
  rw [some]
  refine Vjl.DivisionPolynomials.torsion_of_root h odd ?_
  have polynomial : (curve (s.ev (cls q g a)) (s.ev (cls q g b))).preΨ ℓ =
      ((curve A B).preΨ ℓ).map (algebraMap (ZMod q) K) := by
    rw [constants.curve_eq s.ev]
    exact WeierstrassCurve.map_preΨ _ _ _
  rw [polynomial, abscissa]
  exact evaluation_root divides s.ev

omit [Fact q.Prime] in
theorem separable_of_dvd [Fact q.Prime] [(curve A B).IsElliptic] {ℓ : ℕ} (odd : Odd ℓ)
    (unit : (ℓ : ZMod q) ≠ 0) {h : (ZMod q)[X]} (divides : h ∣ (curve A B).preΨ ℓ) : h.Separable :=
  (Vjl.DivisionPolynomials.separable_preΨ (curve A B) odd unit).of_dvd divides

end Search

end Schoof
