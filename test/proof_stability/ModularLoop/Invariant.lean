/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ModularLoop.Summary

namespace ModularLoop

vjl_loop count_steps.loop1
  invariant 0 ≤ i ∧ i ≤ n
  decreasing n - i

end ModularLoop
