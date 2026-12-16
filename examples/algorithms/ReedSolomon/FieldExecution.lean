/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.Program

open Vjl Vjl.Logic

namespace ReedSolomon

theorem rs_xtime.proof : rs_xtime.Obligations := by
  vjl_auto2 <;> rs_field_close

theorem rs_mul_bits.proof : rs_mul_bits.Obligations := by
  vjl_auto2 <;> rs_field_close

theorem rs_mul.proof : rs_mul.Obligations := by
  vjl_auto2
  rs_field_close

theorem rs_pow.proof : rs_pow.Obligations := by
  vjl_auto2 <;> rs_field_close

theorem rs_inv.proof : rs_inv.Obligations := by
  vjl_auto2

end ReedSolomon
