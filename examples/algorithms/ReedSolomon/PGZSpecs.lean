/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.GaussSpecs
import ReedSolomon.LocatorSpecs
import ReedSolomon.Words
import ReedSolomon.PGZMath

open Matrix Polynomial Finset Vjl Vjl.Logic

noncomputable section

namespace ReedSolomon.PGZ

def system (s : List Int) (d : ℕ) : Matrix (Fin d) (Fin d) GF256 :=
  fun i j => (bytePolynomial s).coeff (i.val+j.val)

def target (s : List Int) (d : ℕ) (i : Fin d) : GF256 :=
  (bytePolynomial s).coeff (i.val+d)

structure Spectrum (s : List Int) {e : ℕ} (point weight : Fin e → GF256) : Prop where
  distinct : Function.Injective point
  nonzero : ∀ i, point i ≠ 0
  active : ∀ i, weight i ≠ 0
  known : ∀ j < s.length, (bytePolynomial s).coeff j = moment point weight (j+1)

structure Attempt (s out : List Int) (degree : Int) : Prop where
  success : out ≠ [] ↔ (system s degree.toNat).det ≠ 0
  size : out ≠ [] → (out.length : Int) = degree+1
  normalized : out ≠ [] → (bytePolynomial out).coeff 0 = 1
  solution : out ≠ [] → ∀ v, (system s degree.toNat).mulVec v = target s degree.toNat →
    ∀ j : Fin degree.toNat, (bytePolynomial out).coeff (degree.toNat - j.val) = v j

def TrialInput (s : List Int) (degree : Int) : Prop :=
  LocatorInput s ∧ 1 ≤ degree ∧ 2*degree ≤ s.length

def HankelPrefix (s mat : List Int) (degree row next : Int) : Prop :=
  MatrixPrefix mat degree row next (fun r j => ofInt s⟦r+j-1⟧)

structure HankelRows (s mat : List Int) (degree width i : Int) : Prop where
  input : TrialInput s degree
  stride : width = degree+1
  shape : MatrixShape mat degree
  lower : 1 ≤ i
  upper : i ≤ degree+1
  built : HankelPrefix s mat degree i 1

structure HankelEntries (s mat : List Int) (degree width i base j : Int) : Prop where
  input : TrialInput s degree
  stride : width = degree+1
  shape : MatrixShape mat degree
  row_lo : 1 ≤ i
  row_hi : i ≤ degree
  offset : base = (i-1)*width
  lower : 1 ≤ j
  upper : j ≤ degree+1
  built : HankelPrefix s mat degree i j

structure Reversed (s solution out : List Int) (degree width j : Int) : Prop where
  input : TrialInput s degree
  stride : width = degree+1
  shape : MatrixShape solution degree
  regular : (system s degree.toNat).det ≠ 0
  solves : (system s degree.toNat).mulVec (rightHandSide (augmented degree.toNat solution)) =
    target s degree.toNat
  size : (out.length : Int) = width
  normalized : (bytePolynomial out).coeff 0 = 1
  lower : 1 ≤ j
  upper : j ≤ width
  built : ∀ l, 1 ≤ l → l < j → (bytePolynomial out).coeff l.toNat =
    ofInt solution⟦(width-l)*width⟧

structure Search (s : List Int) (degree : Int) : Prop where
  input : LocatorInput s
  lower : 0 ≤ degree
  upper : 2*degree ≤ s.length
  remaining : ∀ {e} (point weight : Fin e → GF256), 2*e ≤ s.length →
    Spectrum s point weight → (e : Int) ≤ degree

structure Located (s out : List Int) : Prop where
  size : out.length ≤ s.length+1
  correct : ∀ {e} (point weight : Fin e → GF256), 2*e ≤ s.length → Spectrum s point weight →
    bytePolynomial out = errorLocator univ point

end ReedSolomon.PGZ

namespace ReedSolomon

vjl_spec rs_pgz_try returns fresh
  requires PGZ.TrialInput syndromes degree
  ensures PGZ.Attempt syndromes result degree

vjl_loop rs_pgz_try.loop1 fresh matrix
  invariant PGZ.HankelRows syndromes matrix degree width i
  decreasing degree+1-i, width+1

vjl_loop rs_pgz_try.loop2 fresh matrix
  invariant PGZ.HankelEntries syndromes matrix degree width i base j
  decreasing degree+1-i, width-j

vjl_loop rs_pgz_try.loop3 apart locator solution
  invariant PGZ.Reversed syndromes solution locator degree width j
  decreasing width-j

vjl_spec rs_pgz_locator returns fresh
  requires LocatorInput syndromes
  ensures PGZ.Located syndromes result

vjl_loop rs_pgz_locator.loop1
  invariant PGZ.Search syndromes degree
  decreasing degree

end ReedSolomon
