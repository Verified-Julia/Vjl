/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.MappedSquares
import Mathlib.Tactic.IntervalCases
import Vjl.Proof.Sound

open Vjl
namespace MappedSquares

private abbrev i64 (x : Int) := Value.int .i64 x

@[cbv_opaque] private def allocatedHeap (heap tail : Heap) := heap ++ tail

@[cbv_opaque] private def firstAddress (heap : Heap) := heap.length

@[local cbv_eval] private theorem append_allocations (h tail more : Heap) :
    List.append (allocatedHeap h tail) more = allocatedHeap h (tail ++ more) := by simp [allocatedHeap, List.append_assoc]

@[local cbv_eval] private theorem allocation_count (h tail : Heap) :
    (allocatedHeap h tail).length = firstAddress h + tail.length := by simp [allocatedHeap, firstAddress]

@[local cbv_eval] private theorem read_first (h tail : Heap) :
    (allocatedHeap h tail).get?Internal (firstAddress h) = tail[0]? := by
  change (h ++ tail)[h.length]? = _
  simp [List.getElem?_append_right]

@[local cbv_eval] private theorem read_second (h tail : Heap) :
    (allocatedHeap h tail).get?Internal (firstAddress h).succ = tail[1]? := by
  change (h ++ tail)[h.length + 1]? = _
  simp [List.getElem?_append_right]

@[local cbv_eval] private theorem write_second (h tail : Heap) (obj : Obj) :
    (allocatedHeap h tail).set (firstAddress h).succ obj = allocatedHeap h (tail.set 1 obj) := by
  simp [allocatedHeap, firstAddress, List.set_append_right]

def mapAllocations : Heap :=
  [.vec [i64 1, i64 2, i64 3] (.int .i64), .vec [i64 1, i64 4, i64 9] (.int .i64)]

set_option cbv.warning false in
set_option maxRecDepth 8192 in
theorem vector_execution (i : Int) (lo : 1 ≤ i) (hi : i ≤ 3) (heap : Heap) :
    call prog quiet 350 square_at.id [square_at.self, i64 i] heap = .ok (i64 (i * i)) (heap ++ mapAllocations) := by
  have run : call prog quiet 350 square_at.id [square_at.self, i64 i] (allocatedHeap heap []) =
      .ok (i64 (i * i)) (allocatedHeap heap mapAllocations) := by
    interval_cases i <;> cbv
  simpa only [allocatedHeap, List.append_nil] using run

end MappedSquares
