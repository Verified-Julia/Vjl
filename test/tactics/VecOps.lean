/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.VecOps
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic
namespace VecOps

vjl_spec zeros_len
vjl_spec pop_last
vjl_program

theorem zeros_len.svc : SVC tprog tannot 0 := by
  vjl_auto2

theorem pop_last.svc : SVC tprog tannot 1 := by
  vjl_auto2
  show (v.dropLast.length : Int) = v.length - 1
  simp only [List.length_dropLast]; lia

end VecOps
