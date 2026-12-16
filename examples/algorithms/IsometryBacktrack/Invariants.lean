/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import IsometryBacktrack.Lattice

open IsometryBacktrack.Specs renaming det → specDet

open Vjl Vjl.Logic

set_option autoImplicit false

namespace IsometryBacktrack

open IsoMath

abbrev I64 (x : Int) : Prop := IntTy.i64.InRange x

theorem i64_of_abs {x : Int} (h : |x| ≤ IntTy.i64.max) : I64 x := by
  obtain ⟨lower, upper⟩ := abs_le.mp h
  exact ⟨(by decide : IntTy.i64.min ≤ -IntTy.i64.max).trans lower, upper⟩

def dotL (u v : List Int) (n : Int) : Int := ((irange 1 n).map fun j => u⟦j⟧ * v⟦j⟧).sum

def DotOK (u v : List Int) (n : Int) : Prop :=
  ∀ t ∈ irange 1 n, I64 (u⟦t⟧ * v⟦t⟧) ∧ I64 (dotL u v t)

def tg (x : List Int) (G : List (List Int)) (a c : Int) : Int :=
  ((irange 1 a).map fun a' => x⟦a'⟧ * G⟦a'⟧⟦c⟧).sum

def timesG (x : List Int) (G : List (List Int)) (n : Int) : List Int := (irange 1 n).map fun c => tg x G n c

def TgOK (x : List Int) (G : List (List Int)) (n : Int) : Prop :=
  ∀ a ∈ irange 1 n, ∀ c ∈ irange 1 n, I64 (x⟦a⟧ * G⟦a⟧⟦c⟧) ∧ I64 (tg x G a c)

def Rows (A : List (List Int)) (m n : Int) : Prop :=
  m ≤ A.length ∧ ∀ i ∈ irange 1 m, n ≤ (A⟦i⟧).length

def formL (G : List (List Int)) (v : List Int) (n : Int) : Int := dotL (timesG v G n) v n

def Short (G : List (List Int)) (n b : Int) (v : List Int) : Prop :=
  (v.length : Int) = n ∧ 0 < formL G v n ∧ formL G v n ≤ b

def SV (G : List (List Int)) (n b : Int) (vs : List (List Int)) : Prop :=
  (∀ v, v ∈ vs ↔ Short G n b v) ∧ vs.Nodup

structure GramB (G : List (List Int)) (n M : Int) : Prop where
  nonneg : 0 ≤ n
  gram : Gram G n.toNat
  one : 1 ≤ M
  ent_le : ∀ a b : ℕ, a < n.toNat → b < n.toNat → |ent G a b| ≤ M
  small : 2 * (n.toNat.factorial : Int) ^ 2 * M ^ (2 * n.toNat + 1) ≤ IntTy.i64.max

theorem GramB.dimension_le {G : List (List Int)} {n M : Int} (h : GramB G n M) : n ≤ 12 := by
  by_contra too_large
  have factorial := Nat.factorial_le (show 13 ≤ n.toNat by lia)
  have larger := pow_le_pow_left₀ (by decide : 0 ≤ (Nat.factorial 13 : Int))
    (show (Nat.factorial 13 : Int) ≤ n.toNat.factorial by exact_mod_cast factorial) 2
  have scaled := le_mul_of_one_le_right (show 0 ≤ 2 * (n.toNat.factorial : Int)^2 by positivity)
    (one_le_pow₀ h.one : 1 ≤ M ^ (2 * n.toNat + 1))
  have cutoff : IntTy.i64.max < 2 * (Nat.factorial 13 : Int)^2 := by decide
  linarith only [larger, scaled, cutoff, h.small]

theorem GramB.power_le {G : List (List Int)} {n M : Int} (h : GramB G n M) : M ^ n.toNat ≤ 2^31 := by
  have factorial : (1 : Int) ≤ n.toNat.factorial := by exact_mod_cast Nat.factorial_pos n.toNat
  have exponent : (M ^ n.toNat)^2 ≤ M ^ (2 * n.toNat + 1) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ h.one (by lia)
  have coefficient : (2 : Int) ≤ 2 * (n.toNat.factorial : Int)^2 :=
    le_mul_of_one_le_right (by decide) (one_le_pow₀ factorial)
  have square := (mul_le_mul coefficient exponent (sq_nonneg _) (by positivity)).trans h.small
  by_contra too_large
  have larger := pow_le_pow_left₀ (by decide : (0 : Int) ≤ 2^31) (show (2 : Int)^31 ≤ M ^ n.toNat by lia) 2
  have cutoff : IntTy.i64.max < 2 * ((2 : Int)^31)^2 := by decide
  linarith only [square, larger, cutoff]

abbrev shortVectorLimit : Int := 3^12 * 2^16

def BarOK (G : List (List Int)) (n : Int) (A : List Int) : Prop :=
  (A.length : Int) = n * n ∧ ∀ i ∈ irange 1 n, ∀ j ∈ irange i n,
    A⟦(i - 1) * n + j⟧ = bord (ent G) (i - 1).toNat (i - 1).toNat (j - 1).toNat

def piv (A : List Int) (n k : Int) : Int := if k = 0 then 1 else A⟦(k - 1) * n + k⟧

def lsumP (A : List Int) (n : Int) (x : List Int) (k t : Int) : Int :=
  ((irange (k + 1) t).map fun i => A⟦(k - 1) * n + i⟧ * x⟦i⟧).sum

def lsum (A : List Int) (n : Int) (x : List Int) (k : Int) : Int := lsumP A n x k n

def LsOK (A : List Int) (n : Int) (x : List Int) (k : Int) : Prop :=
  ∀ t ∈ irange (k + 1) n, I64 (A⟦(k - 1) * n + t⟧ * x⟦t⟧) ∧ I64 (lsumP A n x k t)

def wv (A : List Int) (n : Int) (x : List Int) (j : Int) : Int := piv A n j * x⟦j⟧ + lsum A n x j

def pnormAux (A : List Int) (n : Int) (x : List Int) : ℕ → Int
  | 0 => 0
  | d + 1 => (piv A n (n - (d + 1)) * pnormAux A n x d + wv A n x (n - d) * wv A n x (n - d)).tdiv
      (piv A n (n - d))

def pnorm (A : List Int) (n : Int) (x : List Int) (k : Int) : Int := pnormAux A n x (n - k).toNat

def Kv (A : List Int) (n b : Int) (x : List Int) (k : Int) : Int :=
  piv A n (k - 1) * (b * piv A n k - pnorm A n x k)

def loA (A : List Int) (n b : Int) (x : List Int) (k : Int) : Int :=
  if Kv A n b x k < 0 then 1 else -((Int.sqrt (Kv A n b x k) + lsum A n x k).fdiv (piv A n k))

def hiA (A : List Int) (n b : Int) (x : List Int) (k : Int) : Int :=
  if Kv A n b x k < 0 then 0 else (Int.sqrt (Kv A n b x k) - lsum A n x k).fdiv (piv A n k)

def ECtx (A : List Int) (n b : Int) (x : List Int) (k : Int) : Prop :=
  ∃ G M, GramB G n M ∧ BarOK G n A ∧ 0 ≤ b ∧ b ≤ M ∧ n ≤ x.length ∧ 1 ≤ k ∧ k ≤ n ∧
    pnorm A n x k ≤ piv A n k * b

def chunk (st : List Int) (n p : Int) : List Int := (irange 1 n).map fun i => st⟦n * p + i⟧

def foundL (st : List Int) (n : Int) : List (List Int) := (irange 1 ((st.length - n) / n)).map (chunk st n)

def Bef (n : Int) (v x : List Int) (k : Int) : Prop :=
  ∃ i ∈ irange k n, (∀ t ∈ irange (i + 1) n, v⟦t⟧ = x⟦t⟧) ∧ v⟦i⟧ < x⟦i⟧

abbrev enumerationRadix : ℕ := UInt64.size + 1

def muE (st : List Int) (n k : Int) : ℕ :=
  if n < k then 0 else ((irange k n).map fun j => (IntTy.i64.max - st⟦j⟧).toNat * enumerationRadix ^ j.toNat).sum +
    enumerationRadix ^ k.toNat

def unitL (n i : Int) : List Int := (irange 1 n).map fun j => if j = i then 1 else 0

def unitsL (n : Int) : List (List Int) := (irange 1 n).map (unitL n)

def Agr (vg : List Int) (images : List (List Int)) (m : Int) (row : List Int) (n : Int) : Prop :=
  ∀ t ∈ irange 1 m, dotL vg images⟦t⟧ n = row⟦t⟧

def AgOK (vg : List Int) (images : List (List Int)) (m : Int) (row : List Int) (n : Int) : Prop :=
  0 ≤ m ∧ m ≤ images.length ∧ m ≤ row.length ∧ 0 ≤ n ∧ n ≤ vg.length ∧
    ∀ t ∈ irange 1 m, n ≤ (images⟦t⟧).length ∧ DotOK vg images⟦t⟧ n

open Classical in
noncomputable def cntP (vgs : List (List Int)) (norms : List Int) (images : List (List Int)) (m : Int)
    (row : List Int) (target n P : Int) : Int :=
  ((irange 1 P).map fun p => if norms⟦p⟧ = target ∧ Agr vgs⟦p⟧ images m row n then (1 : Int) else 0).sum

noncomputable def cntL (vgs : List (List Int)) (norms : List Int) (images : List (List Int)) (m : Int)
    (row : List Int) (target n : Int) : Int :=
  cntP vgs norms images m row target n norms.length

def CmOK (vgs : List (List Int)) (norms : List Int) (images : List (List Int)) (m : Int) (row : List Int)
    (n : Int) : Prop :=
  norms.length ≤ vgs.length ∧ ∀ p ∈ irange 1 norms.length, AgOK vgs⟦p⟧ images m row n

noncomputable def lcountL (vgs : List (List Int)) (norms : List Int) (GL : List (List Int))
    (units : List (List Int)) (level n : Int) : List Int :=
  (irange 1 n).map fun j => if level < j then cntL vgs norms units level GL⟦j⟧ GL⟦j⟧⟦j⟧ n else 0

def LcOK (vgs : List (List Int)) (norms : List Int) (GL : List (List Int)) (units : List (List Int))
    (level n : Int) : Prop :=
  0 ≤ level ∧ 0 ≤ n ∧ Rows GL n n ∧ ∀ j ∈ irange (level + 1) n, CmOK vgs norms units level GL⟦j⟧ n

def FitsP (vgs : List (List Int)) (norms : List Int) (images : List (List Int)) (level : Int)
    (GL fp : List (List Int)) (n : Int) : Prop :=
  ∀ j ∈ irange (level + 1) n, cntL vgs norms images level GL⟦j⟧ GL⟦j⟧⟦j⟧ n = fp⟦level + 1⟧⟦j⟧

def FitsOK (vgs : List (List Int)) (norms : List Int) (images : List (List Int)) (level : Int)
    (GL fp : List (List Int)) (n : Int) : Prop :=
  0 ≤ level ∧ ∀ j ∈ irange (level + 1) n, j ≤ GL.length ∧ j ≤ (GL⟦j⟧).length ∧ level + 1 ≤ fp.length ∧
    j ≤ (fp⟦level + 1⟧).length ∧ CmOK vgs norms images level GL⟦j⟧ n

def gatherL (vecs : List (List Int)) (choice : List Int) (m : Int) : List (List Int) :=
  (irange 1 m).map fun i => vecs⟦choice⟦i⟧⟧

def AccP (vecs vgs : List (List Int)) (norms : List Int) (GL fp : List (List Int)) (n : Int)
    (images : List (List Int)) (level p : Int) : Prop :=
  norms⟦p⟧ = GL⟦level⟧⟦level⟧ ∧ Agr vgs⟦p⟧ images (level - 1) GL⟦level⟧ n ∧
    FitsP vgs norms (images ++ [vecs⟦p⟧]) level GL fp n

def Bnd (X : Int) (v : List Int) (n : Int) : Prop := (n : Int) ≤ v.length ∧ ∀ j ∈ irange 1 n, |v⟦j⟧| ≤ X

private theorem abs_irange_sum (f : Int → Int) {n bound : Int} (hn : 0 ≤ n)
    (bounded : ∀ i ∈ irange 1 n, |f i| ≤ bound) : |((irange 1 n).map f).sum| ≤ n * bound := by
  lift n to ℕ using hn
  rw [sum_irange]
  calc _ ≤ ∑ j : Fin n, |f ((j : Int) + 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, bound := Finset.sum_le_sum fun j _ => bounded _ (mem_of_nat j.isLt)
    _ = _ := by simp

private theorem bounded_product {a b A B : Int} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a*b| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private theorem prefix_fits (f : Int → Int) {bound n t : Int} (ht : t ∈ irange 1 n)
    (bounded : ∀ i ∈ irange 1 n, |f i| ≤ bound) (fits : n * bound ≤ IntTy.i64.max) :
    I64 (f t) ∧ I64 (((irange 1 t).map f).sum) := by
  obtain ⟨positive, last⟩ := mem_irange.mp ht
  have nn := (abs_nonneg _).trans (bounded t ht)
  have partial_sum := abs_irange_sum f (show 0 ≤ t by lia) fun i hi =>
    bounded i (mem_irange.mpr ⟨(mem_irange.mp hi).1, (mem_irange.mp hi).2.trans last⟩)
  exact ⟨i64_of_abs ((bounded t ht).trans ((le_mul_of_one_le_left nn (positive.trans last)).trans fits)),
    i64_of_abs (partial_sum.trans ((mul_le_mul_of_nonneg_right last nn).trans fits))⟩

theorem dotOK_of (u v : List Int) (n A B : Int) (hu : Bnd A u n) (hv : Bnd B v n)
    (fits : n * (A * B) ≤ IntTy.i64.max) : DotOK u v n := fun _ ht =>
  prefix_fits _ ht (fun j hj => bounded_product (hu.2 j hj) (hv.2 j hj)) fits

theorem tgOK_of (x : List Int) (G : List (List Int)) (n X M : Int) (hx : Bnd X x n)
    (hg : ∀ a ∈ irange 1 n, ∀ c ∈ irange 1 n, |G⟦a⟧⟦c⟧| ≤ M)
    (fits : n * (X * M) ≤ IntTy.i64.max) : TgOK x G n := fun _ ha c hc =>
  prefix_fits _ ha (fun i hi => bounded_product (hx.2 i hi) (hg i hi c hc)) fits

theorem bnd_timesG (x : List Int) (G : List (List Int)) (n X M : Int) (hx : Bnd X x n)
    (hg : ∀ a ∈ irange 1 n, ∀ c ∈ irange 1 n, |G⟦a⟧⟦c⟧| ≤ M) (hn : 0 ≤ n) :
    Bnd (n * (X * M)) (timesG x G n) n := by
  refine ⟨by unfold timesG; rw [length_map_irange _ hn], fun c hc => ?_⟩
  rw [timesG, idx_map_irange _ (mem_irange.mp hc).1 (mem_irange.mp hc).2]
  exact abs_irange_sum _ hn fun j hj => bounded_product (hx.2 j hj) (hg j hj c hc)

def SCtx (vecs vgs : List (List Int)) (norms : List Int) (GL fp : List (List Int)) (n : Int) : Prop :=
  1 ≤ n ∧ (vecs.length : Int) = vgs.length ∧ (vgs.length : Int) = norms.length ∧ Rows GL n n ∧
    n + 1 ≤ fp.length ∧ (∀ l ∈ irange 1 (n + 1), n ≤ (fp⟦l⟧).length) ∧
    ∃ X Y, 0 ≤ X ∧ 0 ≤ Y ∧ n * (X * Y) ≤ IntTy.i64.max ∧
      (∀ p ∈ irange 1 vecs.length, Bnd X vecs⟦p⟧ n) ∧ ∀ p ∈ irange 1 vgs.length, Bnd Y vgs⟦p⟧ n

def ChoiceOK (choice : List Int) (nv m : Int) : Prop :=
  m ≤ choice.length ∧ ∀ i ∈ irange 1 m, 1 ≤ choice⟦i⟧ ∧ choice⟦i⟧ ≤ nv

def GoodC (vecs vgs : List (List Int)) (norms : List Int) (GL fp : List (List Int)) (n : Int)
    (c : List Int) (m : Int) : Prop :=
  ∀ i ∈ irange 1 m, 1 ≤ c⟦i⟧ ∧ c⟦i⟧ ≤ norms.length ∧ AccP vecs vgs norms GL fp n (gatherL vecs c (i - 1)) i c⟦i⟧

def Explored (c π : List Int) (level : Int) : Prop :=
  ∃ i ∈ irange 1 level, (∀ t ∈ irange 1 (i - 1), π⟦t⟧ = c⟦t⟧) ∧ (π⟦i⟧ < c⟦i⟧ ∨ (i = level ∧ π⟦i⟧ = c⟦i⟧))

def posV (choice : List Int) (nv level : Int) : Int :=
  ((irange 1 (level - 1)).map fun i => choice⟦i⟧ * (nv + 2) ^ (choice.length - i).toNat).sum +
    (choice⟦level⟧ + 1) * (nv + 2) ^ (choice.length - level).toNat

def VerP (U GM GL : List (List Int)) (n : Int) : Prop :=
  ∀ i ∈ irange 1 n, ∀ l ∈ irange 1 n, dotL (timesG U⟦i⟧ GM n) U⟦l⟧ n = GL⟦i⟧⟦l⟧

vjl_spec zero_vector returns fresh
  requires 0 ≤ n ∧ n ≤ 12
  ensures result = List.replicate n.toNat 0

vjl_loop zero_vector.loop1
  invariant 0 ≤ i ∧ i ≤ n ∧ v = List.replicate i.toNat 0
  decreasing n - i

structure BarCopy (G : List (List Int)) (n i : Int) (A : List Int) : Prop where
  lo : 0 ≤ i
  hi : i ≤ n
  hlen : (A.length : Int) = i * n
  hA : ∀ a ∈ irange 1 i, ∀ c ∈ irange 1 n, A⟦(a - 1) * n + c⟧ = G⟦a⟧⟦c⟧

structure BarCopy2 (G : List (List Int)) (n i j : Int) (A : List Int) : Prop where
  lo : 1 ≤ i
  hi : i ≤ n
  jlo : 0 ≤ j
  jhi : j ≤ n
  hlen : (A.length : Int) = (i - 1) * n + j
  hA : ∀ a ∈ irange 1 i, ∀ c ∈ irange 1 n, a < i ∨ c ≤ j → A⟦(a - 1) * n + c⟧ = G⟦a⟧⟦c⟧

def stage (k i j : Int) : ℕ := (min k (min (i - 1) (j - 1))).toNat

def bz (G : List (List Int)) (m : ℕ) (i j : Int) : Int := bord (ent G) m (i - 1).toNat (j - 1).toNat

structure BarStep (G : List (List Int)) (n k prev : Int) (A : List Int) : Prop where
  lo : 0 ≤ k
  hi : k ≤ n
  hlen : (A.length : Int) = n * n
  hprev : prev = lead (ent G) k.toNat
  hA : ∀ a ∈ irange 1 n, ∀ c ∈ irange 1 n, A⟦(a - 1) * n + c⟧ = bz G (stage k a c) a c

structure BarRow (G : List (List Int)) (n k prev i akk : Int) (A : List Int) : Prop where
  lo : 1 ≤ k
  hi : k ≤ i
  ihi : i ≤ n
  hlen : (A.length : Int) = n * n
  hprev : prev = lead (ent G) (k - 1).toNat
  hakk : akk = lead (ent G) k.toNat
  hA : ∀ a ∈ irange 1 n, ∀ c ∈ irange 1 n,
    A⟦(a - 1) * n + c⟧ = bz G (stage (if a ≤ i then k else k - 1) a c) a c

structure BarCol (G : List (List Int)) (n k prev i akk aik j : Int) (A : List Int) : Prop where
  lo : 1 ≤ k
  hi : k < i
  ihi : i ≤ n
  jlo : k ≤ j
  jhi : j ≤ n
  hlen : (A.length : Int) = n * n
  hprev : prev = lead (ent G) (k - 1).toNat
  hakk : akk = lead (ent G) k.toNat
  haik : aik = bz G (k - 1).toNat i k
  hA : ∀ a ∈ irange 1 n, ∀ c ∈ irange 1 n,
    A⟦(a - 1) * n + c⟧ = bz G (stage (if a < i ∨ (a = i ∧ c ≤ j) then k else k - 1) a c) a c

vjl_spec bareiss returns fresh
  requires ∃ M, GramB G n M
  ensures BarOK G n result

vjl_loop bareiss.loop1
  invariant BarCopy G n i A
  decreasing n - i

vjl_loop bareiss.loop2
  invariant BarCopy2 G n i j A
  decreasing n - i + 1, n - j

vjl_loop bareiss.loop3
  invariant BarStep G n k prev A
  decreasing n - k

vjl_loop bareiss.loop4
  invariant BarRow G n k prev i akk A
  decreasing n - k + 1, n - i

vjl_loop bareiss.loop5
  invariant BarCol G n k prev i akk aik j A
  decreasing n - k + 1, n - i + 1, n - j

vjl_spec pivot
  requires 0 ≤ k ∧ k ≤ n ∧ (A.length : Int) = n * n
  ensures result = piv A n k

vjl_spec level_sum
  requires 1 ≤ k ∧ k ≤ n ∧ (A.length : Int) = n * n ∧ n ≤ st.length ∧ LsOK A n st k
  ensures result = lsum A n st k

vjl_loop level_sum.loop1
  invariant k ≤ i ∧ i ≤ n ∧ s = lsumP A n st k i
  decreasing n - i

vjl_spec partial_norm
  requires ∃ b, ECtx A n b st k
  ensures result = pnorm A n st k

vjl_loop partial_norm.loop1
  invariant k ≤ j ∧ j ≤ n ∧ P = pnorm A n st j ∧ ∃ b, ECtx A n b st k
  decreasing j - k

vjl_spec isqrt
  requires K ≤ IntTy.i64.max / 2
  ensures result = Int.sqrt K

vjl_loop isqrt.loop1
  invariant 1 ≤ s ∧ s ≤ K ∧ K < (s + 1) * (s + 1) ∧ K ≤ IntTy.i64.max / 2
  decreasing s

vjl_spec level_range
  requires ECtx A n b st k
  ensures result = (loA A n b st k, hiA A n b st k, ())

vjl_spec slice_vector returns fresh
  requires 0 ≤ offset ∧ 0 ≤ n ∧ offset + n ≤ st.length ∧ n ≤ 12
  ensures result = (irange 1 n).map fun i => st⟦offset + i⟧

vjl_loop slice_vector.loop1
  invariant 0 ≤ i ∧ i ≤ n ∧ v = (irange 1 i).map fun i => st⟦offset + i⟧
  decreasing n - i

vjl_spec rows_of returns fresh
  requires 1 ≤ n ∧ n ≤ st.length ∧ (st.length - n) % n = 0 ∧ n ≤ 12 ∧ (st.length - n) / n ≤ shortVectorLimit
  ensures result = foundL st n

vjl_loop rows_of.loop1
  invariant n ≤ p ∧ p ≤ st.length ∧ (p - n) % n = 0 ∧ rows = (irange 1 ((p - n) / n)).map (chunk st n)
  decreasing (st.length : Int) - p

vjl_spec dot
  requires 0 ≤ n ∧ n ≤ u.length ∧ n ≤ v.length ∧ DotOK u v n
  ensures result = dotL u v n

vjl_loop dot.loop1
  invariant 0 ≤ j ∧ j ≤ n ∧ s = dotL u v j
  decreasing n - j

structure TgLoop1 (x : List Int) (G : List (List Int)) (n a : Int) (y : List Int) : Prop where
  lo : 0 ≤ a
  hi : a ≤ n
  len : (y.length : Int) = n
  acc : ∀ c ∈ irange 1 n, y⟦c⟧ = tg x G a c

structure TgLoop2 (x : List Int) (G : List (List Int)) (n a c : Int) (y : List Int) : Prop where
  lo : 1 ≤ a
  hi : a ≤ n
  clo : 0 ≤ c
  chi : c ≤ n
  len : (y.length : Int) = n
  acc : ∀ c' ∈ irange 1 n, y⟦c'⟧ = tg x G (if c' ≤ c then a else a - 1) c'

vjl_spec times_gram returns fresh
  requires 0 ≤ n ∧ n ≤ x.length ∧ Rows G n n ∧ TgOK x G n ∧ n ≤ 12
  ensures result = timesG x G n

vjl_loop times_gram.loop1 fresh y
  invariant TgLoop1 x G n a y
  decreasing n - a

vjl_loop times_gram.loop2 fresh y
  invariant TgLoop2 x G n a c y
  decreasing n - a + 1, n - c

structure EnumLoop (G : List (List Int)) (A : List Int) (n b k : Int) (st : List Int) : Prop where
  ctx : ∃ M, GramB G n M ∧ BarOK G n A ∧ 0 ≤ b ∧ b ≤ M
  n1 : 1 ≤ n
  klo : 1 ≤ k
  khi : k ≤ n + 1
  len : n ≤ st.length
  blocks : (st.length - n) % n = 0
  pn : k ≤ n → pnorm A n st k ≤ piv A n k * b
  above : ∀ j ∈ irange (k + 1) n, loA A n b st j ≤ st⟦j⟧ ∧ st⟦j⟧ ≤ hiA A n b st j
  cur : k ≤ n → loA A n b st k ≤ st⟦k⟧ ∧ st⟦k⟧ ≤ hiA A n b st k + 1
  mem : ∀ v, v ∈ foundL st n ↔ Short G n b v ∧ (k = n + 1 ∨ Bef n v st k)
  nodup : (foundL st n).Nodup

structure EnumPush (G : List (List Int)) (A : List Int) (n b i : Int) (st : List Int) : Prop where
  base : EnumLoop G A n b 1 (st.take ((st.length : Int) - i).toNat)
  short : Short G n b ((irange 1 n).map fun t => st⟦t⟧)
  top : (st.take ((st.length : Int) - i).toNat)⟦1⟧ ≤ hiA A n b (st.take ((st.length : Int) - i).toNat) 1
  room : (st.length : Int) - i + n ≤ 12 * (shortVectorLimit + 2)
  lo : 0 ≤ i
  hi : i ≤ n
  len : n + i ≤ st.length
  pushed : ∀ t ∈ irange 1 i, st⟦st.length - i + t⟧ = st⟦t⟧

vjl_spec enumerate_short returns fresh
  requires (∃ M, GramB G n M ∧ 0 ≤ b ∧ b ≤ M) ∧ 1 ≤ n ∧ BarOK G n A
  ensures SV G n b result ∧ (result.length : Int) ≤ shortVectorLimit

vjl_loop enumerate_short.loop1 fresh st
  invariant EnumLoop G A n b k st
  decreasing muE st n k

vjl_loop enumerate_short.loop2 fresh st
  invariant k = 1 ∧ EnumPush G A n b i st
  decreasing muE st n 1, n - i

vjl_spec short_vectors returns fresh
  requires (∃ M, GramB G n M ∧ 0 ≤ b ∧ b ≤ M) ∧ 1 ≤ n
  ensures SV G n b result ∧ (result.length : Int) ≤ shortVectorLimit

vjl_spec gram_images returns fresh
  requires 0 ≤ n ∧ Rows G n n ∧ (∀ v ∈ vecs, n ≤ v.length ∧ TgOK v G n) ∧
    n ≤ 12 ∧ (vecs.length : Int) ≤ shortVectorLimit
  ensures result = vecs.map fun v => timesG v G n

vjl_loop gram_images.loop1
  invariant 0 ≤ p ∧ p ≤ vecs.length ∧ vgs = (vecs.take p.toNat).map fun v => timesG v G n
  decreasing (vecs.length : Int) - p

vjl_spec norms_of returns fresh
  requires 0 ≤ n ∧ vecs.length ≤ vgs.length ∧ (∀ p ∈ irange 1 vecs.length,
    n ≤ (vgs⟦p⟧).length ∧ n ≤ (vecs⟦p⟧).length ∧ DotOK vgs⟦p⟧ vecs⟦p⟧ n) ∧ (vecs.length : Int) ≤ shortVectorLimit
  ensures result = (irange 1 vecs.length).map fun p => dotL vgs⟦p⟧ vecs⟦p⟧ n

vjl_loop norms_of.loop1
  invariant 0 ≤ p ∧ p ≤ vecs.length ∧ norms = (irange 1 p).map fun p => dotL vgs⟦p⟧ vecs⟦p⟧ n
  decreasing (vecs.length : Int) - p

vjl_spec unit_vectors returns fresh
  requires 0 ≤ n ∧ n ≤ 12
  ensures result = unitsL n

vjl_loop unit_vectors.loop1
  invariant 0 ≤ i ∧ i ≤ n ∧ units = (irange 1 i).map (unitL n)
  decreasing n - i

vjl_spec level_counts returns fresh
  requires LcOK vgs norms GL units level n ∧ n ≤ 12
  ensures result = lcountL vgs norms GL units level n

vjl_loop level_counts.loop1 fresh counts
  invariant level ≤ j ∧ j ≤ max level n ∧ (counts.length : Int) = n ∧ ∀ c ∈ irange 1 n,
    counts⟦c⟧ = if level < c ∧ c ≤ j then cntL vgs norms units level GL⟦c⟧ GL⟦c⟧⟦c⟧ n else 0
  decreasing n - j

vjl_spec fingerprint returns fresh
  requires 0 ≤ n ∧ n ≤ 12 ∧ ∀ l ∈ irange 0 n, LcOK vgs norms GL units l n
  ensures result = (irange 0 n).map fun l => lcountL vgs norms GL units l n

vjl_loop fingerprint.loop1
  invariant 0 ≤ level ∧ level ≤ n + 1 ∧ fp = (irange 0 (level - 1)).map fun l => lcountL vgs norms GL units l n
  decreasing n + 1 - level

vjl_spec count_matching
  requires CmOK vgs norms images m row n
  ensures result = cntL vgs norms images m row target n

vjl_loop count_matching.loop1
  invariant 0 ≤ p ∧ p ≤ norms.length ∧ count = cntP vgs norms images m row target n p ∧ count ≤ p
  decreasing (norms.length : Int) - p

vjl_spec agrees
  requires AgOK vg images m row n
  ensures result = true ↔ Agr vg images m row n

vjl_loop agrees.loop1
  invariant 0 ≤ t ∧ t ≤ m ∧ Agr vg images t row n
  decreasing m - t

vjl_spec fits
  requires FitsOK vgs norms images level GL fp n
  ensures result = true ↔ FitsP vgs norms images level GL fp n

vjl_loop fits.loop1
  invariant level ≤ j ∧ (level ≤ n → j ≤ n) ∧ ∀ j' ∈ irange (level + 1) j,
    cntL vgs norms images level GL⟦j'⟧ GL⟦j'⟧⟦j'⟧ n = fp⟦level + 1⟧⟦j'⟧
  decreasing n - j

vjl_spec append_row returns fresh
  requires (X.length : Int) ≤ 12
  ensures result = X ++ [v]

vjl_loop append_row.loop1
  invariant 0 ≤ i ∧ i ≤ X.length ∧ Z = X.take i.toNat
  decreasing (X.length : Int) - i

vjl_spec gather returns fresh
  requires 0 ≤ m ∧ ChoiceOK choice vecs.length m ∧ m ≤ 12
  ensures result = gatherL vecs choice m

vjl_loop gather.loop1
  invariant 0 ≤ i ∧ i ≤ m ∧ images = gatherL vecs choice i
  decreasing m - i

vjl_spec acceptable
  requires SCtx vecs vgs norms GL fp n ∧ 1 ≤ level ∧ level ≤ n ∧ 1 ≤ p ∧ p ≤ norms.length ∧
    ChoiceOK choice vecs.length (level - 1) ∧ n ≤ 12
  ensures result = true ↔ AccP vecs vgs norms GL fp n (gatherL vecs choice (level - 1)) level p

structure SearchLoop (vecs vgs : List (List Int)) (norms : List Int) (GL fp : List (List Int)) (n level : Int)
    (choice : List Int) (nv : Int) : Prop where
  ctx : SCtx vecs vgs norms GL fp n
  nveq : nv = norms.length
  nvlt : nv < IntTy.i64.max
  lo : 0 ≤ level
  hi : level ≤ n
  len : (choice.length : Int) = n
  good : GoodC vecs vgs norms GL fp n choice (level - 1)
  curr : 1 ≤ level → 0 ≤ choice⟦level⟧ ∧ choice⟦level⟧ ≤ nv
  zeros : ∀ i ∈ irange (level + 1) n, choice⟦i⟧ = 0
  done : ∀ π, GoodC vecs vgs norms GL fp n π n → 1 ≤ level ∧ ¬ Explored choice π level

structure SearchScan (vecs vgs : List (List Int)) (norms : List Int) (GL fp : List (List Int)) (n level : Int)
    (choice : List Int) (nv p : Int) : Prop where
  base : SearchLoop vecs vgs norms GL fp n level choice nv
  lev : 1 ≤ level
  plo : choice⟦level⟧ + 1 ≤ p
  phi : p ≤ nv + 1
  skip : ∀ q ∈ irange (choice⟦level⟧ + 1) (p - 1),
    ¬ AccP vecs vgs norms GL fp n (gatherL vecs choice (level - 1)) level q

vjl_spec search returns fresh
  requires SCtx vecs vgs norms GL fp n ∧ (norms.length : Int) < IntTy.i64.max ∧ n ≤ 12
  ensures (result = [] → ∀ π, ¬ GoodC vecs vgs norms GL fp n π n) ∧
    (result ≠ [] → ∃ π, GoodC vecs vgs norms GL fp n π n ∧ result = gatherL vecs π n)

vjl_loop search.loop1 fresh choice
  invariant SearchLoop vecs vgs norms GL fp n level choice nv
  decreasing (nv + 2) ^ n.toNat - posV choice nv level

vjl_loop search.loop2 fresh choice
  invariant SearchScan vecs vgs norms GL fp n level choice nv p
  decreasing (nv + 2) ^ n.toNat - posV choice nv level, nv + 1 - p

vjl_spec verify
  requires 0 ≤ n ∧ Rows U n n ∧ Rows GM n n ∧ Rows GL n n ∧
    (∀ i ∈ irange 1 n, TgOK U⟦i⟧ GM n ∧ ∀ l ∈ irange 1 n, DotOK (timesG U⟦i⟧ GM n) U⟦l⟧ n) ∧ n ≤ 12
  ensures result = true ↔ VerP U GM GL n

vjl_loop verify.loop1
  invariant 0 ≤ i ∧ i ≤ n ∧ ∀ i' ∈ irange 1 i, ∀ l ∈ irange 1 n, dotL (timesG U⟦i'⟧ GM n) U⟦l⟧ n = GL⟦i'⟧⟦l⟧
  decreasing n - i

vjl_loop verify.loop2
  invariant 1 ≤ i ∧ i ≤ n ∧ 0 ≤ l ∧ l ≤ n ∧ ug = timesG U⟦i⟧ GM n ∧
    (∀ i' ∈ irange 1 (i - 1), ∀ l' ∈ irange 1 n, dotL (timesG U⟦i'⟧ GM n) U⟦l'⟧ n = GL⟦i'⟧⟦l'⟧) ∧
    ∀ l' ∈ irange 1 l, dotL ug U⟦l'⟧ n = GL⟦i⟧⟦l'⟧
  decreasing n - i + 1, n - l

structure TopCtx (GL GM : List (List Int)) (M : Int) : Prop where
  pos : 1 ≤ GL.length
  len : GM.length = GL.length
  gL : GramB GL GL.length M
  gM : GramB GM GL.length M
  det : specDet GL GL.length = specDet GM GL.length

structure TopLoop (GL GM : List (List Int)) (i b n : Int) (none : List (List Int)) : Prop where
  ctx : ∃ M, TopCtx GL GM M
  nlen : n = GL.length
  none : none = []
  lo : 0 ≤ i
  hi : i ≤ n
  bnn : 0 ≤ b
  bge : ∀ j ∈ irange 1 i, GL⟦j⟧⟦j⟧ ≤ b
  bin : b = 0 ∨ ∃ j ∈ irange 1 i, b = GL⟦j⟧⟦j⟧

vjl_spec isometry_backtrack

vjl_loop isometry_backtrack.loop1
  invariant TopLoop GL GM i b n none
  decreasing n - i

vjl_spec is_isometric_backtrack

vjl_program

end IsometryBacktrack

open Vjl Vjl.Logic

namespace IsometryBacktrack.PQ
open IsoMath

def ImgOK (vecs images : List (List Int)) (m : Int) : Prop :=
  m ≤ images.length ∧ ∀ t ∈ irange 1 m, ∃ q ∈ irange 1 vecs.length, images⟦t⟧ = vecs⟦q⟧

def Sm (c : List Int) (B L m : Int) : Int := ((irange 1 m).map fun i => c⟦i⟧ * B ^ (L - i).toNat).sum

end IsometryBacktrack.PQ

namespace IsometryBacktrack.PS
open IsoMath

set_option hygiene false in
macro "oarith" : tactic => `(tactic| (simp only [Obl, i64_iff, max_i64, min_i64] at *; vjl_lia))

end IsometryBacktrack.PS

namespace IsometryBacktrack
open IsoMath

def xf (x : List Int) : ℕ → ℤ := fun j => x⟦(j : ℤ) + 1⟧

structure EB (G : List (List Int)) (A : List Int) (n b : Int) (x : List Int) (k D M X : Int) : Prop where
  gb : GramB G n M
  bar : BarOK G n A
  b0 : 0 ≤ b
  bM : b ≤ M
  n1 : 1 ≤ n
  k0 : 0 ≤ k
  kn : k ≤ n
  len : n ≤ x.length
  M1 : 1 ≤ M
  X0 : 0 ≤ X
  MD : M ≤ D
  nX : n * X ≤ D * M
  nnX : n * n * M * (X * X) ≤ D * D * M
  small : 2 * (D * D * M) ≤ IntTy.i64.max
  en : ∀ i ∈ irange 1 n, ∀ j ∈ irange i n, |A⟦(i - 1) * n + j⟧| ≤ D
  pv : ∀ i ∈ irange 0 n, 1 ≤ piv A n i ∧ piv A n i ≤ D
  coord : ∀ j ∈ irange (k + 1) n, |x⟦j⟧| ≤ X
  pn : ∀ j ∈ irange k n, 0 ≤ pnorm A n x j ∧ pnorm A n x j ≤ piv A n j * b
  wsq : ∀ j ∈ irange (k + 1) n, wv A n x j * wv A n x j ≤ piv A n j * piv A n (j - 1) * b
  gent : ∀ a ∈ irange 1 n, ∀ c ∈ irange 1 n, |G⟦a⟧⟦c⟧| ≤ M

set_option hygiene false in
macro "eb_of_ctx" : tactic =>
  `(tactic| (subst_vars; have hc0 := ‹ECtx _ _ _ _ _›; obtain ⟨G, D, M, X, E, hk1⟩ := ectx_eb hc0))

def Agree (x y : List Int) (a c : Int) : Prop := ∀ t ∈ irange a c, x⟦t⟧ = y⟦t⟧

def xs (st : List Int) (n : Int) : List Int := (irange 1 n).map fun t => st⟦t⟧

def SB (st : List Int) (k n : Int) : ℕ :=
  ((irange k n).map fun j => (IntTy.i64.max - st⟦j⟧).toNat * enumerationRadix ^ j.toNat).sum

set_option hygiene false in
macro "enum_L" : tactic =>
  `(tactic| (subst_vars; (try dsimp only at *); have L := EnumLoop.mk ctx n1 klo khi len blocks pn above cur mem nodup))

set_option hygiene false in
macro "enum_P" : tactic =>
  `(tactic| (subst_vars; (try dsimp only at *); have P := EnumPush.mk (EnumLoop.mk ctx n1 klo khi len blocks pn above cur mem nodup) short top room lo hi ‹_ + _ ≤ _› pushed))

set_option hygiene false in
macro "enum_E" : tactic =>
  `(tactic| (subst_vars; obtain ⟨M, hG, b0, bM⟩ := ‹∃ M, GramB G n M ∧ 0 ≤ b ∧ b ≤ M›; have L := enum_entry hG ‹_› b0 bM ‹_›))

end IsometryBacktrack

namespace IsometryBacktrack
open IsoMath Matrix

def vecOf (u : List Int) (N : ℕ) : Fin N → ℤ := fun a => u⟦(a : ℤ) + 1⟧

set_option hygiene false in
macro "req" : tactic => `(tactic| first | assumption | exact ⟨‹_›, ‹_›, ‹_›⟩)

def Qb (N : ℕ) (M : ℤ) : ℤ := ((N - 1).factorial : ℤ) * M ^ N

set_option hygiene false in
macro "top_post" : tactic => `(tactic| (
  obtain ⟨M, hc⟩ := ctx
  subst nlen
  subst_vars
  have hN : 1 ≤ GL.length := hc.pos
  have hiN : i = GL.length := by vjl_lia
  subst hiN
  have hbM : b ≤ M := b_le hc le_rfl bin
  have gLr := gram_nat hc.gL
  have gMr := gram_nat hc.gM))

end IsometryBacktrack
