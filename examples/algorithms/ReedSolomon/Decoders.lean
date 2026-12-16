/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.CorrectionProof
import ReedSolomon.PGZLocator

open Vjl Vjl.Logic

namespace ReedSolomon

theorem rs_pgz.entry.proof : rs_pgz.entry.Obligations := by
  vjl_auto2
  case «rs_pgz.entry.pre.rs_pgz_locator» => rs_locator_input
  case «rs_pgz.entry.post(res)» =>
    have params : Specs.rs_parameters received k := by assumption
    apply corrects_of_repair params.1 ⟨by assumption, by assumption⟩ _ (by assumption)
    exact PGZ.Located.locates ⟨by assumption, by assumption⟩ (by assumption) (Int.ofNat_le.mp params.2)

theorem rs_berlekamp_massey.entry.proof : rs_berlekamp_massey.entry.Obligations := by
  vjl_auto2
  case «rs_berlekamp_massey.entry.pre.rs_bm_locator» => rs_locator_input
  case «rs_berlekamp_massey.entry.post(res)» =>
    have params : Specs.rs_parameters received k := by assumption
    apply corrects_of_repair params.1 ⟨by assumption, by assumption⟩ _ (by assumption)
    exact locates_of_key_equation (by assumption) (Int.ofNat_le.mp params.2)
      ⟨by assumption, by assumption, by assumption⟩

end ReedSolomon
