/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Partitions.Program

open Vjl Vjl.Logic

namespace Partitions

theorem _search_down__vec_i64__i64__i64__inbounds.proof : _search_down__vec_i64__i64__i64__inbounds.Obligations := by
  vjl_auto2

theorem _add_capped__i128__i64.proof : _add_capped__i128__i64.Obligations := by
  vjl_auto2
  all_goals simp_all [IntTy.InRange]
  all_goals exact trivial

theorem _add_capped__i64__i64.proof : _add_capped__i64__i64.Obligations := by
  vjl_auto2
  all_goals simp_all [IntTy.InRange]
  all_goals exact trivial

theorem _add_capped__i64__i64__inbounds.proof : _add_capped__i64__i64__inbounds.Obligations := by
  vjl_auto2
  all_goals simp_all [IntTy.InRange]
  all_goals exact trivial

end Partitions
