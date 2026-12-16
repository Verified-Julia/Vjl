/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.ScaleReading
import Numerical.RelativeError
import Vjl.Proof.Logic.Verify

open Vjl
namespace ScaleReading

vjl_spec scale_reading ensures result = multiplier * reading
vjl_program

theorem scaled {multiplier reading reference : Int} (h : scale_reading.requires multiplier reading reference) :
    scale_reading.ensures multiplier reading reference (multiplier * reading) := by
  have hr : Numerical.RelativeError (1/100) (reference : ℝ) reading := by
    simpa [scale_reading.requires, Contract.present, Numerical.RelativeError] using h
  simpa [scale_reading.ensures, Contract.present, Numerical.RelativeError] using hr.scale (multiplier : ℝ)

theorem verified : Claims := by
  vjl_verify for scale_reading [scaled]
  case «scale_reading.Defined» => norm_num [scale_reading.Defined, Contract.present]
  case «scale_reading.Satisfiable» =>
    refine ⟨_, [], 0, 0, 0, rfl, trivial, trivial, trivial, ?_⟩
    norm_num [scale_reading.requires, Contract.present]

end ScaleReading
