/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Model.Spec

namespace GammaUnit

abbrev scale : Int := 2 ^ 96
abbrev logTwo : Int := 0xb17217f7d1cf79abc9e3b398
abbrev invENumerator : Int := 133877442384
abbrev invEDenominator : Int := 363916618873

def fixedSeries (p q : Int) (n offset : Nat) : Int :=
  match n with
  | 0 => 0
  | n + 1 => (q * (scale + 64 * fixedSeries p q n (offset + 1))).fdiv ((offset + 1 : Nat) * q + p)

def fixedExp (p q : Int) (n offset : Nat) : Int :=
  match n with
  | 0 => scale
  | n + 1 => scale + (logTwo * p * fixedExp p q n (offset + 1)).fdiv (scale * q * (offset + 1 : Nat))

def unitKernel (p q : Int) : Int :=
  let series := fixedSeries p q 256 0
  let expterm := fixedExp p q 31 0
  (64 * invENumerator ^ 64 * expterm ^ 6 * series).fdiv (invEDenominator ^ 64 * scale ^ 6)

end GammaUnit
