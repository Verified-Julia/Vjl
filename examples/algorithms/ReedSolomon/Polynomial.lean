/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.PolynomialModel
import ReedSolomon.Field

open Polynomial Vjl Vjl.Logic

noncomputable section

namespace ReedSolomon

def polyAxpy (p q : List Int) (scale shift : Int) : GF256[X] :=
  bytePolynomial p + C (ofInt scale) * X ^ shift.toNat * bytePolynomial q

def productPrefix (p q : List Int) (k i : ℕ) : GF256 :=
  ∑ j ∈ Finset.range i, (bytePolynomial p).coeff j * (bytePolynomial q).coeff (k - j)

structure DegreeResult (p : List Int) (d : Int) : Prop where
  lower : -1 ≤ d
  upper : d < p.length
  normalized : Canonical (p.take (d + 1).toNat)
  value : bytePolynomial (p.take (d + 1).toNat) = bytePolynomial p

structure DegreeLoop (p : List Int) (k : Int) : Prop where
  lower : 0 ≤ k
  upper : k ≤ p.length
  trailing : ∀ j, k.toNat ≤ j → ofInt (p.getD j 0) = 0

structure AxpyResult (p q : List Int) (scale shift : Int) (out : List Int) : Prop where
  normalized : Canonical out
  size : (out.length : Int) ≤ max (p.length : Int) (shift + q.length)
  value : bytePolynomial out = polyAxpy p q scale shift

structure AxpyLoop (p q : List Int) (scale shift i : Int) (out : List Int) (n : Int) : Prop where
  shift_lo : 0 ≤ shift
  extent : n = max (p.length : Int) (shift + q.length)
  capacity : n ≤ 2048
  size : (out.length : Int) = n
  index_lo : 1 ≤ i
  index_hi : i ≤ n + 1
  assigned : ∀ j < (i - 1).toNat, ofInt (out.getD j 0) = (polyAxpy p q scale shift).coeff j

structure ProductLoop (p q : List Int) (k a last i : Int) : Prop where
  k_lo : 0 ≤ k
  k_hi : k ≤ 1024
  endpoint : last = min k (p.length - 1 : Int)
  index_lo : max 0 (k + 1 - q.length) ≤ i
  index_hi : i ≤ k + 1
  partial_sum : ofInt a = productPrefix p q k.toNat i.toNat

vjl_spec rs_poly_degree
  ensures DegreeResult p result

vjl_loop rs_poly_degree.loop1
  invariant DegreeLoop p k
  decreasing k

vjl_spec rs_poly_monomial returns fresh
  requires 0 ≤ k ∧ k ≤ 1024
  ensures Canonical result ∧ bytePolynomial result = C (ofInt a) * X ^ k.toNat

vjl_spec rs_poly_axpy returns fresh
  requires 0 ≤ shift ∧ max (p.length : Int) (shift + q.length) ≤ 2048
  ensures AxpyResult p q scale shift result

vjl_loop rs_poly_axpy.loop1 fresh out
  invariant AxpyLoop p q scale shift i out n
  decreasing n + 1 - i

vjl_spec rs_poly_coeff_product
  requires 0 ≤ k ∧ k ≤ 1024
  ensures ofInt result = (bytePolynomial p * bytePolynomial q).coeff k.toNat ∧ IntTy.u8.InRange result

vjl_loop rs_poly_coeff_product.loop1
  invariant ProductLoop p q k a last i
  decreasing last + 1 - i

end ReedSolomon
