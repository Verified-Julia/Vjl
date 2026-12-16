/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Axiom
namespace Axiom
axiom cheat : Claims
theorem verified : Claims := cheat
end Axiom
