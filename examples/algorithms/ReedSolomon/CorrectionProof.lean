/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.Correction
import ReedSolomon.Program

open Vjl Vjl.Logic

namespace ReedSolomon

theorem locates_of_key_equation {received s locator : List Int} (typed : ByteWord received)
    (bound : received.length ≤ 255) (h : LocatorResult s locator) :
    LocatesErrors received s locator := by
  intro x bytes _ enough observed
  apply h.correct (k := (errorSupport received x).card) (answer :=
    ⟨errorLocator (errorSupport received x) rsPoint, errorEvaluator (errorSupport received x) rsPoint
      (errorAmplitude received x)⟩) _ enough
  rw [observed]
  exact errorSolution _ _ _ _ (rsPoint_injective bound).injOn (fun i _ => rsPoint_ne_zero i)
    (fun _ hi => errorAmplitude_ne_zero typed bytes hi)

theorem syndrome_input {received s : List Int} {k : Int} (dimension : 1 ≤ k ∧ k ≤ received.length)
    (bound : received.length ≤ 255) (data : Syndromes received k s) : LocatorInput s := by
  unfold LocatorInput
  rw [data.size]
  constructor <;> lia


private theorem forney_contract {received s locator out : List Int} {k : Int}
    (params : Specs.rs_parameters received k) (typed : ByteWord received)
    (data : Syndromes received k s) (locator_result : LocatorResult s locator)
    (size : out.length = received.length)
    (values : ∀ j < received.length, out.getD j 0 = toInt (forneyValue received s locator j)) : Specs.rs_corrects received k out := by
  have bound : received.length ≤ 255 := Int.ofNat_le.mp params.2
  exact corrects_of_repair params.1 data (locates_of_key_equation typed bound locator_result)
    (forneyRepairs typed bound size values)

macro "rs_locator_input" : tactic => `(tactic|
  exact syndrome_input (dimension := (show Specs.rs_parameters _ _ from by assumption).1)
    (bound := Int.ofNat_le.mp (show Specs.rs_parameters _ _ from by assumption).2)
    ⟨by assumption, by assumption⟩)

macro "rs_forney_contract" : tactic => `(tactic|
  exact forney_contract (by assumption) (by assumption) ⟨by assumption, by assumption⟩
    ⟨by assumption, by assumption, by assumption⟩ (by assumption) (by assumption))

theorem rs_sugiyama.entry.proof : rs_sugiyama.entry.Obligations := by
  vjl_auto2
  case «rs_sugiyama.entry.pre.rs_sugiyama_locator» => rs_locator_input
  case «rs_sugiyama.entry.post(res)» => rs_forney_contract

theorem rs_forney.entry.proof : rs_forney.entry.Obligations := by
  vjl_auto2
  case «rs_forney.entry.pre.rs_bm_locator» => rs_locator_input
  case «rs_forney.entry.post(res)» => rs_forney_contract

end ReedSolomon
