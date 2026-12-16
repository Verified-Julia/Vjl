/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.GaussianCells
import ReedSolomon.Elimination

open Matrix Vjl

namespace ReedSolomon

private def matrixIndex {n r : Int} (lo : 1 ≤ r) (hi : r ≤ n) : Fin n.toNat :=
  ⟨(r-1).toNat, by lia⟩

private theorem index_position {n r : Int} (lo : 1 ≤ r) (hi : r ≤ n) :
    (((matrixIndex lo hi).val : Nat) : Int)+1 = r := by
  change ((r-1).toNat : Int) + 1 = r
  lia

private theorem position_eq {n r : Int} (lo : 1 ≤ r) (hi : r ≤ n) (i : Fin n.toNat) :
    (i.val : Int) + 1 = r ↔ i = matrixIndex lo hi := by
  constructor
  · intro h
    apply Fin.ext
    change i.val = (r - 1).toNat
    lia
  · rintro rfl
    exact index_position _ _

private theorem eliminated_matrix {input out : List Int} {n col pivot : Int}
    (col_lo : 1 ≤ col) (pivot_ge : col ≤ pivot) (pivot_hi : pivot ≤ n)
    (result : Eliminated input out n col pivot) :
    augmented n.toNat out = Gauss.eliminate (augmented n.toNat input)
      (matrixIndex col_lo (pivot_ge.trans pivot_hi)) (matrixIndex (col_lo.trans pivot_ge) pivot_hi) := by
  let c := matrixIndex col_lo (pivot_ge.trans pivot_hi)
  let p := matrixIndex (col_lo.trans pivot_ge) pivot_hi
  have hn : 0 ≤ n := by lia
  funext i j
  have ir := i.isLt
  have jr := j.isLt
  have cell := result.cells ((i.val : Int)+1) ((j.val : Int)+1)
    (by lia) (by lia) (by lia) (by lia) (Or.inl (by lia))
  rw [augmented_cell _ hn, cell]
  change reducedCell input n col pivot ((i.val : Int)+1) ((j.val : Int)+1) =
    Gauss.act (augmented n.toNat input) c p (fun r => augmented n.toNat input r j) i
  have hc : (c.val : Int) + 1 = col := index_position _ _
  have hp : (p.val : Int) + 1 = pivot := index_position _ _
  have ic : (i.val : Int) + 1 = col ↔ i = c := position_eq _ _ _
  have ip : (i.val : Int) + 1 = pivot ↔ i = p := position_eq _ _ _
  by_cases same : i = c <;> by_cases swap : i = p <;>
    simp only [reducedCell, Gauss.act, Gauss.sourceRow, coefficients, augmented_cell _ hn, Fin.val_castSucc,
      hc, hp, ic, ip, same, swap, if_true, if_false]
  have pc : p ≠ c := fun eq => same (swap.trans eq)
  have different : pivot ≠ col := fun h => pc ((position_eq col_lo (pivot_ge.trans pivot_hi) p).mp (hp.trans h))
  simp [pc, different]

theorem reduction_step {original current out : List Int} {n col pivot : Int}
    (before : Reduction original current n col) (col_hi : col ≤ n) (range : col ≤ pivot ∧ pivot ≤ n)
    (nonzero : Cell current n pivot col ≠ 0) (result : Eliminated current out n col pivot) :
    Reduction original out n (col+1) := by
  let c := matrixIndex before.column_lo col_hi
  let p := matrixIndex (before.column_lo.trans range.1) range.2
  have hn : 0 ≤ n := by have := before.shape.1; lia
  have nz : coefficients (augmented n.toNat current) p c ≠ 0 := by
    simpa only [coefficients, augmented_cell _ hn, Fin.val_castSucc, c, p, index_position] using nonzero
  have matrix : augmented n.toNat out = Gauss.eliminate (augmented n.toNat current) c p :=
    eliminated_matrix before.column_lo range.1 range.2 result
  have step := Gauss.equivalent_eliminate (augmented n.toNat current) nz
  have prev := before.processed
  have processed := Gauss.reduced_eliminate (col := c) (pivot := p) prev
    (by change (col-1).toNat ≤ (pivot-1).toNat; lia) nz
  refine ⟨before.shape, result.size.trans before.size, by have := before.column_lo; lia, by lia, ?_, ?_⟩
  · rw [matrix]
    exact before.equivalent.trans step
  · rw [matrix]
    convert processed using 2
    change (col+1-1).toNat = (col-1).toNat+1
    have := before.column_lo
    lia

theorem reduction_singular {original current : List Int} {n col : Int} (before : Reduction original current n col)
    (col_hi : col ≤ n) (absent : ∀ i, col ≤ i → i ≤ n → Cell current n i col = 0) :
    (coefficients (augmented n.toNat original)).det = 0 := by
  let c := matrixIndex before.column_lo col_hi
  have hn : 0 ≤ n := by have := before.shape.1; lia
  have zero := Gauss.singular_of_no_pivot (col := c) before.processed (by
    intro i hi
    have lower : (col-1).toNat ≤ i.val := hi
    have upper := i.isLt
    have base := before.column_lo
    simpa only [coefficients, augmented_cell _ hn, Fin.val_castSucc, c, index_position] using
      absent ((i.val : Int)+1) (by lia) (by lia))
  exact not_not.mp fun nz => before.equivalent.regular.mp nz zero

theorem reduction_done {original current : List Int} {n col : Int} (before : Reduction original current n col)
    (finished : n < col) : ReducedSystem original n current := by
  have hn := before.shape.1
  have full : (col-1).toNat = n.toNat := by have := before.column_hi; lia
  have identity := Gauss.ReducedThrough.full (full ▸ before.processed)
  have size := before.size
  have count := before.shape.2.2
  have pos : 0 < n*(n+1) := mul_pos (by lia) (by lia)
  have nonempty : current ≠ [] := fun h => by simp [h] at size; lia
  have regular : (coefficients (augmented n.toNat original)).det ≠ 0 :=
    before.equivalent.regular.mpr (by rw [identity]; simp)
  refine ⟨⟨fun _ => regular, fun _ => nonempty⟩, fun _ => size, fun _ => ?_⟩
  exact (before.equivalent.solutions _).mpr (by rw [identity, Matrix.one_mulVec])

end ReedSolomon
