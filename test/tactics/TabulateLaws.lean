/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

namespace TabulateLaws

example (tab : List Int) (j : Int) (hj : j < tab.length)
    (zero : ∀ t, 0 ≤ t → t < j → tab⟦t + 1⟧ = 0) : ∀ t, 0 ≤ t → t < j + 1 → tab⟦j + 1 ↦ 0⟧⟦t + 1⟧ = 0 :=
  Tabulates.extend zero (Int.le_refl 0) rfl (by lia) rfl

example (v : List Int) (i x : Int) (hn : i ≤ v.length) (hx : x = 2 * i)
    (done : Tabulates v 0 (i - 1) (fun t => 2 * (t + 1))) : Tabulates (v⟦i ↦ x⟧) 0 i (fun t => 2 * (t + 1)) :=
  done.extend (Int.le_refl 0) (by lia) hn (by rw [hx]; congr 1; lia)

example (tab : List Int) (old : Int → Int) (r j l e : Int) (hj : j % 2 ^ l.toNat = r) (hj0 : 0 ≤ j) (hjn : j < tab.length)
    (H : Tabulates tab 0 tab.length (fun t => if t % 2 ^ l.toNat = r ∧ t < j then e else old t)) :
    Tabulates (tab⟦j + 1 ↦ e⟧) 0 tab.length
      (fun t => if t % 2 ^ l.toNat = r ∧ t < j + 2 ^ l.toNat then e else old t) :=
  H.stride_mod (Int.le_refl 0) rfl (two_pow_pos _) hj hj0 hjn rfl

example (tab : List Int) (old : Int → Int) (r l e : Int) (hr : r < 2 ^ l.toNat)
    (H : Tabulates tab 0 tab.length old) :
    Tabulates tab 0 tab.length (fun t => if t % 2 ^ l.toNat = r ∧ t < r then e else old t) :=
  H.start_mod (Int.le_refl 0) (Int.le_refl r) hr _

example (tab : List Int) (old : Int → Int) (r j l e : Int) (hj : tab.length ≤ j)
    (H : Tabulates tab 0 tab.length (fun t => if t % 2 ^ l.toNat = r ∧ t < j then e else old t)) :
    Tabulates tab 0 tab.length (fun t => if t % 2 ^ l.toNat = r then e else old t) :=
  H.finish_mod hj

example (r i l : Int) (h0 : 0 ≤ r) (h : r < 2 ^ l.toNat) :
    (r + i * 2 ^ l.toNat) % 2 ^ l.toNat = r ∧ (r + i * 2 ^ l.toNat) / 2 ^ l.toNat = i :=
  ⟨stride_emod h0 h, stride_ediv h0 h⟩

example (tab : List Int) (f g : Int → Int) (n j s : Int) (hs : 0 < s) (hj0 : 0 ≤ j) (hjn : j < tab.length)
    (same : ∀ t, j < t → t < j + s → g t = f t) (H : Tabulates tab 0 n (fun t => if t < j then g t else f t)) :
    Tabulates (tab⟦j + 1 ↦ g j⟧) 0 n (fun t => if t < j + s then g t else f t) :=
  H.stride (Int.le_refl 0) rfl hs hj0 hjn rfl same

example (tab : List Int) (f g : Int → Int) (n j : Int) (hj0 : 0 ≤ j) (hjn : j < tab.length) (hn : n ≤ j + 1)
    (H : Tabulates tab 0 n (fun t => if t < j then g t else f t)) : Tabulates (tab⟦j + 1 ↦ g j⟧) 0 n g :=
  (H.fill (Int.le_refl 0) rfl hj0 hjn rfl).finish hn

example (tab fast : List Int) (F : Int → Int → Int) (j e : Int) (hj0 : 0 ≤ j) (hj : j < 2048)
    (htl : j + 1 ≤ tab.length) (hfl : (fast.length : Int) = 2048)
    (fmir : Tabulates fast 0 2048 (fun t => F t tab⟦t + 1⟧)) :
    Tabulates (fast⟦j + 1 ↦ F j e⟧) 0 2048 (fun t => F t (tab⟦j + 1 ↦ e⟧)⟦t + 1⟧) :=
  fmir.mirror (Int.le_refl 0) rfl hj0 (by lia) (by lia) rfl

example (xs dt : List Int) (f : Int → Int) (k : Int) (hk : k + 1 ≤ xs.length)
    (hold : Tabulates xs 0 k (fun t => f dt⟦t + 1⟧)) :
    Tabulates (xs⟦k + 1 ↦ f dt⟦k + 1⟧⟧) 0 (k + 1) (fun t => f dt⟦t + 1⟧) :=
  hold.extend (Int.le_refl 0) rfl hk rfl

example (xs : List Int) (n : Int) (f : Int → Int) :
    Tabulates xs 0 n f ↔ ∀ t : Nat, (t : Int) < n → xs⟦(t : Int) + 1⟧ = f t := tabulates_iff_nat

example (L : List Int) (n : Int) (f : Int → Int) (hn0 : 0 ≤ n) (hn : n ≤ L.length)
    (hf : ∀ k, 0 ≤ k → k < n → L⟦k + 1⟧ = f k) : L.take n.toNat = (irange 0 (n - 1)).map f :=
  Tabulates.take_eq_map_irange hf hn0 hn

example (a b : List Int) (n : Int) (f : Int → Int) (Ha : Tabulates a 0 n f) (Hb : Tabulates b 0 n f)
    (la : (a.length : Int) = n) (lb : (b.length : Int) = n) : a = b :=
  Ha.ext Hb la lb

example (y : List Int) (n : Int) (F : Int → Int) (h : ∀ c' ∈ irange 1 n, y⟦c'⟧ = F c') :
    Tabulates y 0 n (fun t => F (t + 1)) := by
  simpa using Tabulates.of_irange h

example (a : List Int) (n : Int) (f : Int → Int) (H : Tabulates a 0 n f) (b : List Int) (hn : n ≤ a.length) :
    Tabulates (a ++ b) 0 n f ∧ Tabulates (a.map (· + 1)) 0 n (fun t => f t + 1) :=
  ⟨H.append_left (Int.le_refl 0) hn b, H.map (Int.le_refl 0) hn _⟩

example (a : List Int) (n v : Int) (f : Int → Int) (H : Tabulates a 0 n f) (hl : (a.length : Int) = n)
    (hv : v = f n) : Tabulates (a ++ [v]) 0 (n + 1) f :=
  H.push (Int.le_refl 0) hl hv

example (n : Nat) : Tabulates (List.replicate n (0 : Int)) 0 n (fun _ => 0) :=
  Tabulates.replicate n 0 (Int.le_refl 0) (Int.le_refl _)

example (x y z : List Int) (a c : Int) (h : Tabulates x a c (fun t => y⟦t + 1⟧))
    (h' : Tabulates y a c (fun t => z⟦t + 1⟧)) : Tabulates z a c (fun t => x⟦t + 1⟧) :=
  (h.trans h').symm

example (st : List Int) (p v a c : Int) (hp : 1 ≤ p) (ha : p ≤ a) (h0 : 0 ≤ a) :
    Tabulates (st⟦p ↦ v⟧) a c (fun t => st⟦t + 1⟧) :=
  Tabulates.set_outside (fun _ _ _ => rfl) h0 v hp (Or.inl ha)

example (a : List Int) (n j v : Int) (f : Int → Int) (H : Tabulates a 0 n f) (h0 : 0 ≤ j) (hj : j < a.length) :
    Tabulates (a⟦j + 1 ↦ v⟧) 0 n (fun t => if t = j then v else f t) :=
  H.set (Int.le_refl 0) v rfl h0 hj

example (v x : List Int) (a c : Int) (h : a ≤ c) :
    Tabulates v (a - 1) c (fun t => x⟦t + 1⟧) ↔ v⟦a⟧ = x⟦a⟧ ∧ Tabulates v a c (fun t => x⟦t + 1⟧) := by
  rw [Tabulates.split_low (by lia), Int.sub_add_cancel]

end TabulateLaws
