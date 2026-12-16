/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.VectorGrowth

open Vjl.ArrayGrowth

namespace Orbmod2.Algorithm

def packedLimit : Nat := 2^60-1

def resultLimit : Nat := 545222025168310964

def todoLimit : Nat := 1058375744679798471

theorem packed_capacity : 8*packedLimit < 2^63-2 ∧ 2^63-2 ≤ 8*(packedLimit+1) := by decide

theorem result_capacity : capacityAfter 146 = resultLimit ∧ 16*resultLimit < 2^63-2 ∧
    2^63-2 ≤ 16*nextCapacity resultLimit := by decide +kernel

theorem todo_capacity : capacityAfter 151 = todoLimit ∧ 8*todoLimit < 2^63-2 ∧
    2^63-2 ≤ 8*nextCapacity todoLimit := by decide +kernel

end Orbmod2.Algorithm
