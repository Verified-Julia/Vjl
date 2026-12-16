/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Verify

open Vjl

namespace Partitions

abbrev valuesInput (v mu : List Int) : Prop :=
  (mu.length : Int) = v.length ∧
    (∀ i ∈ irange 1 ((v.length : Int) - 1), v⟦i⟧ < v⟦i + 1⟧) ∧
    (∀ j ∈ irange 1 (v.length : Int), v⟦j⟧ > 0) ∧ ∀ j ∈ irange 1 (mu.length : Int), mu⟦j⟧ > 0

def available (n k : Int) (v mu : List Int) (j : Int) : Int :=
  if (1 ≤ j ∧ j ≤ (v.length : Int)) ∧ v⟦j⟧ ≤ n then min (min mu⟦j⟧ k) (n.tdiv v⟦j⟧) else 0

def availableSum (n k : Int) (v mu : List Int) : Int :=
  ((irange 1 (v.length : Int)).map fun j => available n k v mu j * v⟦j⟧).sum

def cap (C : List Int) (l : Nat) : Int := C⟦(l : Int) + 1⟧ - C⟦(l : Int)⟧

def Lst (w C : List Int) : Nat → Int → Int → List (List Int)
  | 0, t, s => if t = 0 ∧ s = 0 then [[]] else []
  | l + 1, t, s => ((List.range ((min (cap C (l + 1)) t).toNat + 1)).reverse).flatMap fun (a : Nat) =>
      (Lst w C l (t - (a : Int)) (s - (a : Int) * w⟦((l + 1 : Nat) : Int)⟧)).map
        (List.replicate a w⟦((l + 1 : Nat) : Int)⟧ ++ ·)

def Below (w C : List Int) (l m : Nat) (t s : Int) : List (List Int) :=
  ((List.range m).reverse).flatMap fun (a : Nat) =>
    (Lst w C (l - 1) (t - (a : Int)) (s - (a : Int) * w⟦(l : Int)⟧)).map (List.replicate a w⟦(l : Int)⟧ ++ ·)

def MaxS (w C : List Int) : Nat → Int → Int
  | 0, _ => 0
  | l + 1, t => if t ≤ 0 then 0 else
      min (cap C (l + 1)) t * w⟦((l + 1 : Nat) : Int)⟧ + MaxS w C l (t - min (cap C (l + 1)) t)

structure Levels (w C : List Int) (r : Nat) : Prop where
  w_pos : ∀ l : Nat, 1 ≤ l → l ≤ r → 0 < w⟦(l : Int)⟧
  w_inc : ∀ l : Nat, 1 ≤ l → l < r → w⟦(l : Int)⟧ < w⟦(l : Int) + 1⟧
  C_zero : C⟦1⟧ = 0
  cap_nonneg : ∀ l : Nat, 1 ≤ l → l ≤ r → 0 ≤ cap C l

structure MinTable (w C : List Int) (r : Nat) (k : Int) (ms : List Int) : Prop where
  zero : ms⟦1⟧ = 0
  step : ∀ t : Int, 1 ≤ t → t ≤ k →
    ∃ l : Nat, 1 ≤ l ∧ l ≤ r ∧ C⟦(l : Int)⟧ < t ∧ t ≤ C⟦(l : Int) + 1⟧ ∧ ms⟦t + 1⟧ = ms⟦t⟧ + w⟦(l : Int)⟧

def SumTable (w C : List Int) (r : Nat) (sums : List Int) : Prop :=
  sums⟦1⟧ = 0 ∧ ∀ l : Nat, 1 ≤ l → l ≤ r → sums⟦(l : Int) + 1⟧ = sums⟦(l : Int)⟧ + cap C l * w⟦(l : Int)⟧

def parts (w : List Int) : List (Int × Int) → List Int
  | [] => []
  | (l, a) :: frames => List.replicate a.toNat w⟦l⟧ ++ parts w frames

def Tail (w C : List Int) : List (Int × Int) → Int → Int → List Int → List (List Int)
  | [], _, _, _ => []
  | (l, a) :: frames, t, s, pre =>
      Tail w C frames (t - a) (s - a * w⟦l⟧) (pre ++ List.replicate a.toNat w⟦l⟧) ++
        (Below w C l.toNat a.toNat t s).map (pre ++ ·)

def used : List (Int × Int) → Int
  | [] => 0
  | (_, a) :: frames => a + used frames

def usedSum (w : List Int) : List (Int × Int) → Int
  | [] => 0
  | (l, a) :: frames => a * w⟦l⟧ + usedSum w frames

def Desc (K : Int) : Int → List (Int × Int) → Prop
  | _, [] => True
  | top, (l, a) :: frames => 1 ≤ l ∧ l ≤ top ∧ 1 ≤ a ∧ a ≤ K ∧ Desc K (l - 1) frames

theorem used_nonneg {K top : Int} {g : List (Int × Int)} (descending : Desc K top g) : 0 ≤ used g := by
  induction g generalizing top with
  | nil => exact Int.le_refl _
  | cons frame g ih =>
    obtain ⟨l, a⟩ := frame
    obtain ⟨-, -, count, -, rest⟩ := descending
    have previous := ih rest
    simp only [used]
    lia

theorem sums_mono {w C sums : List Int} {r : Nat} (D : Levels w C r) (S : SumTable w C r sums) (j m : Nat)
    (below : j ≤ m) (level : m ≤ r) : sums⟦(j : Int) + 1⟧ ≤ sums⟦(m : Int) + 1⟧ := by
  induction m with
  | zero =>
    have same : j = 0 := by lia
    simp [same]
  | succ m ih =>
    by_cases same : j = m + 1
    · simp [same]
    · have step := S.2 (m + 1) (by lia) level
      have capacity := D.cap_nonneg (m + 1) (by lia) level
      have value := D.w_pos (m + 1) (by lia) level
      have product := Int.mul_nonneg capacity (Int.le_of_lt value)
      have previous := ih (by lia) (by lia)
      push_cast at step product ⊢
      lia

def weight (base : Nat) : List (Int × Int) → Nat
  | [] => 0
  | (l, a) :: frames => a.toNat * base ^ l.toNat + weight base frames

end Partitions
