/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Stage.Facts

open Lean Meta Elab Tactic

namespace Vjl.Logic.Stage

theorem min_nonpos (t : IntTy) : t.min ≤ 0 := by cases t <;> decide

theorem max_nonneg (t : IntTy) : 0 ≤ t.max := by cases t <;> decide

theorem max_lt_pow (t : IntTy) : t.max < 2 ^ t.bits := by cases t <;> decide

theorem two_pow_pos (k : Nat) : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)

theorem two_pow_le {m k : Nat} (h : m ≤ k) : (2 : Int) ^ m ≤ 2 ^ k := by
  have := Int.ofNat_le.mpr (Nat.pow_le_pow_right (n := 2) (by decide) h)
  rwa [Int.natCast_pow, Int.natCast_pow] at this

theorem two_pow_le_lit {e K : Nat} {v : Int} (h : e ≤ K) (hv : (2 : Int) ^ K = v) : (2 : Int) ^ e ≤ v :=
  hv ▸ two_pow_le h

theorem lit_le_two_pow {e K : Nat} {v : Int} (h : K ≤ e) (hv : (2 : Int) ^ K = v) : v ≤ (2 : Int) ^ e :=
  hv ▸ two_pow_le h

theorem pow_toNat_le_max (t : IntTy) (n : Int) (K : Nat) (hK : (2 : Int) ^ K ≤ t.max) (hn : n ≤ K) :
    (2 : Int) ^ n.toNat ≤ t.max :=
  Int.le_trans (two_pow_le (by lia)) hK

theorem pow_dvd_bits {t : IntTy} {k : Nat} (h : (2 : Int) ^ k - 1 ≤ t.max) : (2 : Int) ^ k ∣ 2 ^ t.bits := by
  have hk : k ≤ t.bits := Nat.le_of_not_lt fun hlt => by
    have h1 := two_pow_le (Nat.succ_le_of_lt hlt)
    have h2 := max_lt_pow t
    have h3 := two_pow_pos t.bits
    rw [Int.pow_succ] at h1
    lia
  exact ⟨2 ^ (t.bits - k), by rw [← Int.pow_add, Nat.add_sub_cancel' hk]⟩

theorem unsigned_mask {t : IntTy} {k : Nat} (h : (2 : Int) ^ k - 1 ≤ t.max) :
    unsignedOf t (2 ^ k - 1) = 2 ^ k - 1 := by
  have hp := two_pow_pos k
  have hm := max_lt_pow t
  have hc : ((2 ^ k - 1 : Nat) : Int) = (2 : Int) ^ k - 1 := by
    rw [Int.ofNat_sub Nat.one_le_two_pow, Int.natCast_pow]
    rfl
  unfold unsignedOf
  rw [Int.emod_eq_of_lt (by lia) (by lia), ← hc, Int.toNat_natCast]

theorem unsigned_low (t : IntTy) (a : Int) (k : Nat) (h : (2 : Int) ^ k - 1 ≤ t.max) :
    ((unsignedOf t a % 2 ^ k : Nat) : Int) = a % 2 ^ k := by
  have hb := two_pow_pos t.bits
  unfold unsignedOf
  rw [Int.natCast_emod, Int.toNat_of_nonneg (Int.emod_nonneg _ (by lia)), Int.natCast_pow]
  exact Int.emod_emod_of_dvd a (pow_dvd_bits h)

theorem wrap_and_low (t : IntTy) (a b c : Int) (k K : Nat) (hK : (2 : Int) ^ K - 1 ≤ t.max) (hk : k ≤ K)
    (hc : c = 2 ^ k) (hb : b = c - 1) : t.wrap (BitOp.apply t .and a b) = a % c := by
  subst hb hc
  have h : (2 : Int) ^ k - 1 ≤ t.max := Int.le_trans (by have := two_pow_le hk; lia) hK
  have hp := two_pow_pos k
  have h0 := Int.emod_nonneg a (Int.ne_of_gt hp)
  have h1 := Int.emod_lt_of_pos a hp
  have := min_nonpos t
  simp only [BitOp.apply, unsigned_mask h, Nat.and_two_pow_sub_one_eq_mod, unsigned_low t a k h]
  exact IntTy.wrap_eq_self ⟨by lia, by lia⟩

theorem wrap_and_low' (t : IntTy) (a b c : Int) (k K : Nat) (hK : (2 : Int) ^ K - 1 ≤ t.max) (hk : k ≤ K)
    (hc : c = 2 ^ k) (hb : b = c - 1) : t.wrap (BitOp.apply t .and b a) = a % c := by
  rw [← wrap_and_low t a b c k K hK hk hc hb]
  simp only [BitOp.apply, Nat.and_comm]

theorem wrap_shl (t : IntTy) (a n c : Int) (hc : c = 2 ^ n.toNat) (hn : 0 ≤ n ∧ n < t.bits)
    (hr : t.InRange (a * c)) : t.wrap (BitOp.apply t .shl a n) = a * c := by
  subst hc
  simp only [BitOp.apply, ite_eq_left hn]
  exact IntTy.wrap_eq_self hr

theorem wrap_shl_one (t : IntTy) (n c : Int) (hc : c = 2 ^ n.toNat) (hn : 0 ≤ n ∧ n < t.bits) (hr : c ≤ t.max) :
    t.wrap (BitOp.apply t .shl 1 n) = c := by
  subst hc
  have := min_nonpos t
  have := two_pow_pos n.toNat
  simp only [BitOp.apply, ite_eq_left hn, Int.one_mul]
  exact IntTy.wrap_eq_self ⟨by lia, hr⟩

theorem wrap_ashr (t : IntTy) (a n c : Int) (hc : c = 2 ^ n.toNat) (hn : 0 ≤ n ∧ n < t.bits)
    (ha : t.InRange a) : t.wrap (BitOp.apply t .ashr a n) = a / c := by
  subst hc
  have hp := two_pow_pos n.toNat
  have hmin := min_nonpos t
  have hmax := max_nonneg t
  obtain ⟨h1, h2⟩ := ha
  simp only [BitOp.apply, ite_eq_left hn]
  apply IntTy.wrap_eq_self
  rcases Int.le_total 0 a with a0 | a0
  · exact ⟨Int.le_trans hmin (Int.ediv_nonneg a0 (Int.le_of_lt hp)), Int.le_trans (Int.ediv_le_self _ a0) h2⟩
  · have lo : a ≤ a / 2 ^ n.toNat := Int.le_ediv_of_mul_le hp (by
      have := Int.mul_le_mul_of_nonpos_left a0 (show 1 ≤ (2 : Int) ^ n.toNat by lia)
      lia)
    have hi : a / 2 ^ n.toNat ≤ 0 := by
      have := Int.ediv_le_ediv hp a0
      rwa [Int.zero_ediv] at this
    exact ⟨Int.le_trans h1 lo, Int.le_trans hi hmax⟩

theorem wrap_lshr (t : IntTy) (a n c : Int) (hc : c = 2 ^ n.toNat) (hn : 0 ≤ n ∧ n < t.bits)
    (ha : 0 ≤ a ∧ a ≤ t.max) : t.wrap (BitOp.apply t .lshr a n) = a / c := by
  subst hc
  have hp := two_pow_pos n.toNat
  have hm := max_lt_pow t
  have hu : unsignedOf t a = a.toNat := by
    unfold unsignedOf
    rw [Int.emod_eq_of_lt ha.1 (by lia)]
  have hd : ((a.toNat / 2 ^ n.toNat : Nat) : Int) = a / 2 ^ n.toNat := by
    rw [Int.natCast_ediv, Int.toNat_of_nonneg ha.1, Int.natCast_pow]
    rfl
  simp only [BitOp.apply, ite_eq_left hn, hu, hd]
  exact IntTy.wrap_eq_self ⟨Int.le_trans (min_nonpos t) (Int.ediv_nonneg ha.1 (Int.le_of_lt hp)),
    Int.le_trans (Int.ediv_le_self _ ha.1) ha.2⟩

theorem nat_pow_cast (k : Nat) : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by
  rw [Int.natCast_pow]
  rfl

theorem wrap_or_add (t : IntTy) (a b c : Int) (k : Nat) (hc : c = 2 ^ k) (ha : 0 ≤ a ∧ a % c = 0)
    (hb : 0 ≤ b ∧ b < c) (hr : a + b ≤ t.max) : t.wrap (BitOp.apply t .or a b) = a + b := by
  subst hc
  obtain ⟨ha0, hak⟩ := ha
  obtain ⟨hb0, hbk⟩ := hb
  have hm := max_lt_pow t
  have hp := two_pow_pos k
  have hmin := min_nonpos t
  have hua : unsignedOf t a = a.toNat := by
    unfold unsignedOf
    rw [Int.emod_eq_of_lt ha0 (by lia)]
  have hub : unsignedOf t b = b.toNat := by
    unfold unsignedOf
    rw [Int.emod_eq_of_lt hb0 (by lia)]
  have hq0 : 0 ≤ a / 2 ^ k := Int.ediv_nonneg ha0 (Int.le_of_lt hp)
  have hq : a.toNat = (a / 2 ^ k).toNat <<< k := by
    rw [Nat.shiftLeft_eq]
    apply Int.ofNat_inj.mp
    rw [Int.natCast_mul, Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hq0, nat_pow_cast]
    exact (Int.ediv_mul_cancel_of_emod_eq_zero hak).symm
  have hbn : b.toNat < 2 ^ k := by
    have : ((b.toNat : Nat) : Int) < ((2 ^ k : Nat) : Int) := by
      rw [Int.toNat_of_nonneg hb0, nat_pow_cast]
      exact hbk
    exact Int.ofNat_lt.mp this
  simp only [BitOp.apply, hua, hub]
  rw [hq, ← Nat.shiftLeft_add_eq_or_of_lt hbn, ← hq, Int.natCast_add, Int.toNat_of_nonneg ha0,
    Int.toNat_of_nonneg hb0]
  exact IntTy.wrap_eq_self ⟨by lia, hr⟩

theorem wrap_or_add' (t : IntTy) (a b c : Int) (k : Nat) (hc : c = 2 ^ k) (ha : 0 ≤ a ∧ a % c = 0)
    (hb : 0 ≤ b ∧ b < c) (hr : a + b ≤ t.max) : t.wrap (BitOp.apply t .or b a) = a + b := by
  rw [← wrap_or_add t a b c k hc ha hb hr]
  simp only [BitOp.apply, Nat.or_comm]

theorem wrap_or_bounds (t : IntTy) (a b : Int) (K : Nat) (hK : (2 : Int) ^ K - 1 ≤ t.max)
    (ha : 0 ≤ a ∧ a < 2 ^ K) (hb : 0 ≤ b ∧ b < 2 ^ K) :
    a ≤ t.wrap (BitOp.apply t .or a b) ∧ b ≤ t.wrap (BitOp.apply t .or a b) ∧
      t.wrap (BitOp.apply t .or a b) ≤ a + b := by
  obtain ⟨ha0, haK⟩ := ha
  obtain ⟨hb0, hbK⟩ := hb
  have hm := max_lt_pow t
  have hmin := min_nonpos t
  have hua : unsignedOf t a = a.toNat := by
    unfold unsignedOf
    rw [Int.emod_eq_of_lt ha0 (by lia)]
  have hub : unsignedOf t b = b.toNat := by
    unfold unsignedOf
    rw [Int.emod_eq_of_lt hb0 (by lia)]
  have haN : a.toNat < 2 ^ K := by
    have : ((a.toNat : Nat) : Int) < ((2 ^ K : Nat) : Int) := by
      rw [Int.toNat_of_nonneg ha0, nat_pow_cast]
      exact haK
    exact Int.ofNat_lt.mp this
  have hbN : b.toNat < 2 ^ K := by
    have : ((b.toNat : Nat) : Int) < ((2 ^ K : Nat) : Int) := by
      rw [Int.toNat_of_nonneg hb0, nat_pow_cast]
      exact hbK
    exact Int.ofNat_lt.mp this
  have hlt : ((a.toNat ||| b.toNat : Nat) : Int) < 2 ^ K := by
    rw [← nat_pow_cast]
    exact Int.ofNat_lt.mpr (Nat.or_lt_two_pow haN hbN)
  have h1 : ((a.toNat : Nat) : Int) ≤ ((a.toNat ||| b.toNat : Nat) : Int) := Int.ofNat_le.mpr Nat.left_le_or
  have h2 : ((b.toNat : Nat) : Int) ≤ ((a.toNat ||| b.toNat : Nat) : Int) := Int.ofNat_le.mpr Nat.right_le_or
  have h3 : ((a.toNat ||| b.toNat : Nat) : Int) ≤ ((a.toNat + b.toNat : Nat) : Int) := Int.ofNat_le.mpr Nat.or_le_add
  rw [Int.natCast_add, Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0] at h3
  rw [Int.toNat_of_nonneg ha0] at h1
  rw [Int.toNat_of_nonneg hb0] at h2
  simp only [BitOp.apply, hua, hub]
  rw [IntTy.wrap_eq_self ⟨by lia, by lia⟩]
  exact ⟨h1, h2, h3⟩

theorem or_low_ones (q m : Nat) (h : q < 2 ^ m) : q ||| (2 ^ m - 1) = 2 ^ m - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < m
  · simp [hi]
  · have : q.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by lia)))
    simp [hi, this]

theorem nat_or_run (x j m : Nat) (h : x < 2 ^ (j + m)) :
    x ||| (2 ^ m - 1) <<< j = x % 2 ^ j + (2 ^ m - 1) <<< j := by
  have hq : x / 2 ^ j < 2 ^ m := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j), ← Nat.pow_add, Nat.add_comm]
    exact h
  have hr : x % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
  have hx : x = (x / 2 ^ j) <<< j ||| x % 2 ^ j := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt hr, Nat.shiftLeft_eq, Nat.mul_comm]
    exact (Nat.div_add_mod x (2 ^ j)).symm
  conv => lhs; rw [hx]
  rw [Nat.or_comm ((x / 2 ^ j) <<< j), Nat.or_assoc, ← Nat.shiftLeft_or_distrib, or_low_ones _ _ hq,
    Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hr, Nat.add_comm]

theorem wrap_or_run (t : IntTy) (a c d : Int) (j m : Nat) (hc : c = (2 ^ m - 1) * 2 ^ j) (hd : d = 2 ^ j)
    (hK : (2 : Int) ^ (j + m) - 1 ≤ t.max) (ha : 0 ≤ a ∧ a < 2 ^ (j + m)) :
    t.wrap (BitOp.apply t .or a c) = a % d + c := by
  subst hc hd
  obtain ⟨ha0, haK⟩ := ha
  have hm := max_lt_pow t
  have hmin := min_nonpos t
  have hpm := two_pow_pos m
  have hpj := two_pow_pos j
  have hc0 : 0 ≤ ((2 : Int) ^ m - 1) * 2 ^ j := Int.mul_nonneg (by lia) (Int.le_of_lt hpj)
  have hcK : ((2 : Int) ^ m - 1) * 2 ^ j < 2 ^ (j + m) := by
    rw [Int.pow_add, Int.mul_comm ((2 : Int) ^ j)]
    have := Int.mul_lt_mul_of_pos_right (show (2 : Int) ^ m - 1 < 2 ^ m by lia) hpj
    lia
  have hua : unsignedOf t a = a.toNat := by
    unfold unsignedOf
    rw [Int.emod_eq_of_lt ha0 (by lia)]
  have huc : unsignedOf t (((2 : Int) ^ m - 1) * 2 ^ j) = (2 ^ m - 1) <<< j := by
    unfold unsignedOf
    rw [Int.emod_eq_of_lt hc0 (by lia)]
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg hc0, Nat.shiftLeft_eq, Int.natCast_mul, Int.ofNat_sub Nat.one_le_two_pow, nat_pow_cast,
      nat_pow_cast]
    rfl
  have haN : a.toNat < 2 ^ (j + m) := by
    have : ((a.toNat : Nat) : Int) < ((2 ^ (j + m) : Nat) : Int) := by
      rw [Int.toNat_of_nonneg ha0, nat_pow_cast]
      exact haK
    exact Int.ofNat_lt.mp this
  have hcast : (((a.toNat % 2 ^ j + (2 ^ m - 1) <<< j : Nat)) : Int) = a % 2 ^ j + ((2 : Int) ^ m - 1) * 2 ^ j := by
    rw [Int.natCast_add, Int.natCast_emod, Int.toNat_of_nonneg ha0, nat_pow_cast, Nat.shiftLeft_eq, Int.natCast_mul,
      Int.ofNat_sub Nat.one_le_two_pow, nat_pow_cast, nat_pow_cast]
    rfl
  have hmod := Int.emod_lt_of_pos a hpj
  have hmod0 := Int.emod_nonneg a (Int.ne_of_gt hpj)
  simp only [BitOp.apply, hua, huc]
  rw [nat_or_run _ _ _ haN, hcast]
  apply IntTy.wrap_eq_self
  constructor
  · lia
  · have : a % 2 ^ j + ((2 : Int) ^ m - 1) * 2 ^ j < 2 ^ (j + m) := by
      rw [Int.pow_add, Int.mul_comm ((2 : Int) ^ j)]
      have := Int.mul_le_mul_of_nonneg_right (show (2 : Int) ^ m - 1 ≤ 2 ^ m - 1 by lia) (Int.le_of_lt hpj)
      rw [Int.sub_mul, Int.one_mul] at this ⊢
      lia
    lia

theorem wrap_or_run' (t : IntTy) (a c d : Int) (j m : Nat) (hc : c = (2 ^ m - 1) * 2 ^ j) (hd : d = 2 ^ j)
    (hK : (2 : Int) ^ (j + m) - 1 ≤ t.max) (ha : 0 ≤ a ∧ a < 2 ^ (j + m)) :
    t.wrap (BitOp.apply t .or c a) = a % d + c := by
  rw [← wrap_or_run t a c d j m hc hd hK ha]
  simp only [BitOp.apply, Nat.or_comm]

theorem ediv_two_pow_bounds {a : Int} (k : Nat) (h : 0 ≤ a) : 0 ≤ a / 2 ^ k ∧ a / 2 ^ k ≤ a :=
  ⟨Int.ediv_nonneg h (Int.le_of_lt (two_pow_pos k)), Int.ediv_le_self _ h⟩

theorem emod_two_pow_bounds (a : Int) (k : Nat) : 0 ≤ a % 2 ^ k ∧ a % 2 ^ k < 2 ^ k :=
  ⟨Int.emod_nonneg a (Int.ne_of_gt (two_pow_pos k)), Int.emod_lt_of_pos a (two_pow_pos k)⟩

theorem emod_of_bounds {a c : Int} (h : 0 ≤ a ∧ a < c) : a % c = a := Int.emod_eq_of_lt h.1 h.2

theorem pow_form (n : Int) : (2 : Int) ^ n.toNat = 2 ^ n.toNat := rfl

theorem nat_pow_form (k : Nat) : (2 : Int) ^ k = 2 ^ k := rfl

structure Width where
  bits : Nat
  min : Int
  max : Int
  range : Name

def width? (t : Expr) : Option Width :=
  match t.consumeMData with
  | .const ``IntTy.i8 _ => some ⟨8, -128, 127, ``inRange_i8⟩
  | .const ``IntTy.i16 _ => some ⟨16, -32768, 32767, ``inRange_i16⟩
  | .const ``IntTy.i32 _ => some ⟨32, -2147483648, 2147483647, ``inRange_i32⟩
  | .const ``IntTy.i64 _ => some ⟨64, -9223372036854775808, 9223372036854775807, ``inRange_i64⟩
  | .const ``IntTy.i128 _ => some ⟨128, -170141183460469231731687303715884105728,
      170141183460469231731687303715884105727, ``inRange_i128⟩
  | .const ``IntTy.u8 _ => some ⟨8, 0, 255, ``inRange_u8⟩
  | .const ``IntTy.u16 _ => some ⟨16, 0, 65535, ``inRange_u16⟩
  | .const ``IntTy.u32 _ => some ⟨32, 0, 4294967295, ``inRange_u32⟩
  | .const ``IntTy.u64 _ => some ⟨64, 0, 18446744073709551615, ``inRange_u64⟩
  | .const ``IntTy.u128 _ => some ⟨128, 0, 340282366920938463463374607431768211455, ``inRange_u128⟩
  | _ => none

def Width.maskBits (w : Width) : Nat := if w.min < 0 then w.bits - 1 else w.bits

structure Sides where
  proofs : Std.HashMap Expr (Option Expr) := {}
  calls : Nat := 32

abbrev SideCache := IO.Ref Sides

def closedProof? (p : Expr) : MetaM (Option Expr) := do
  if p.hasFVar || p.hasMVar then return none
  let s ← saveState
  try
    let d ← mkDecide p
    let r ← withAtLeastTransparency .default <| whnf d
    unless r.isConstOf ``true do s.restore; return none
    return some (mkApp3 (mkConst ``of_decide_eq_true) p d.appArg! (← mkEqRefl (mkConst ``true)))
  catch _ =>
    s.restore
    return none

def rangeIff (w : Width) (x : Expr) : MetaM (Expr × Expr) := do
  let iff := mkApp (mkConst w.range) x
  let ty ← whnfR (← inferType iff)
  return (iff, ty.getArg! 1)

partial def arithFact (ty : Expr) : MetaM Bool := do
  let ty := ty.consumeMData
  if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Or 2 || ty.isAppOfArity ``Iff 2 then
    return (← arithFact (ty.getArg! 0)) && (← arithFact (ty.getArg! 1))
  if ty.isAppOfArity ``Not 1 then return ← arithFact ty.appArg!
  if let .forallE _ a b _ := ty then
    return !b.hasLooseBVars && (← arithFact a) && (← arithFact b)
  Route.arithHyp ty

def relevantFacts (start : Array FVarId) (cap : Nat := 24) (hops : Nat := 2) : MetaM (Array Expr) := do
  let fvs (e : Expr) : MetaM (Array FVarId) := do return (collectFVars {} (← instantiateMVars e)).fvarIds
  let mut vars : Std.HashSet FVarId := start.foldl (·.insert ·) {}
  let mut cands : Array (Expr × Array FVarId) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    unless ← isProp ty do continue
    if ty.isAppOfArity ``IntTy.InRange 2 then
      if let some w := width? (ty.getArg! 0) then
        let (iff, b) ← rangeIff w (ty.getArg! 1)
        cands := cands.push (mkApp4 (mkConst ``Iff.mp) ty b iff d.toExpr, ← fvs ty)
    else if ← arithFact ty then
      cands := cands.push (d.toExpr, ← fvs ty)
  let mut keep : Array Expr := #[]
  let mut taken : Std.HashSet Nat := {}
  for _ in [0:hops] do
    let mut found : Array FVarId := #[]
    for i in [0:cands.size] do
      let (f, fs) := cands[i]!
      if taken.contains i || keep.size ≥ cap || !fs.any vars.contains then continue
      taken := taken.insert i
      keep := keep.push f
      found := found ++ fs
    vars := found.foldl (·.insert ·) vars
  return keep

def omegaFocused (p : Expr) : MetaM (Option Expr) := do
  let m ← mkFreshExprSyntheticOpaqueMVar p
  let s ← saveState
  try
    let some g ← m.mvarId!.falseOrByContra | return some (← instantiateMVars m)
    g.withContext do
      let start := (collectFVars {} (← instantiateMVars (← g.getType))).fvarIds ++
        (collectFVars {} (← instantiateMVars p)).fvarIds
      let facts ← relevantFacts start
      let last ← (← getLCtx).lastDecl.mapM fun d => pure d.toExpr
      let facts := match last with
        | some h => if facts.contains h then facts else facts.push h
        | none => facts
      withOptions (Route.vjl.omegaBudget.set · 4000) (Route.omegaOpaque facts.toList g)
    return some (← instantiateMVars m)
  catch _ =>
    s.restore
    return none

def side (cache : SideCache) (p : Expr) : MetaM (Option Expr) := do
  if let some r := (← cache.get).proofs[p]? then return r
  let r ← go
  cache.modify fun c => { c with proofs := c.proofs.insert p r }
  return r
where
  go : MetaM (Option Expr) := do
    if !p.hasFVar && !p.hasMVar then return ← closedProof? p
    for d in ← getLCtx do
      if !d.isImplementationDetail && d.type.consumeMData == p then return some d.toExpr
    let c ← cache.get
    if c.calls == 0 then return none
    cache.set { c with calls := c.calls - 1 }
    omegaFocused p

def inRange (cache : SideCache) (w : Width) (t x : Expr) : MetaM (Option Expr) := do
  let p := mkApp2 (mkConst ``IntTy.InRange) t x
  for d in ← getLCtx do
    if !d.isImplementationDetail && d.type.consumeMData == p then return some d.toExpr
  let (iff, bounds) ← rangeIff w x
  let some h ← side cache bounds | return none
  return some (mkApp4 (mkConst ``Iff.mpr) p bounds iff h)

def powOf (n : Expr) : MetaM Expr := do
  return (← inferType (mkApp (mkConst ``pow_form) n)).appFn!.appArg!

def natPowOf (k : Expr) : MetaM Expr := do
  return (← inferType (mkApp (mkConst ``nat_pow_form) k)).appFn!.appArg!

def hypsOf (lem : Name) (args : Array Expr) : MetaM (Array Expr) := do
  let mut ty ← instantiateForall (← inferType (mkConst lem)) args
  let mut out := #[]
  repeat
    match ty with
    | .forallE _ d b _ =>
      out := out.push d
      ty := b
    | _ => break
  return out

def mkAnd (a b : Expr) : Expr := mkApp2 (mkConst ``And) a b

def countFacts (cache : SideCache) (w : Width) (n : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let some hn ← side cache (mkAnd (← mkAppM ``LE.le #[toExpr (0 : Int), n]) (← mkAppM ``LT.lt #[n, toExpr (w.bits : Int)]))
    | return none
  if let some v := n.int? then
    let c : Expr := toExpr ((2 : Int) ^ v.toNat)
    let some hc ← closedProof? (← mkEq c (← powOf n)) | return none
    return some (c, hc, hn)
  let c ← powOf n
  return some (c, ← mkEqRefl c, hn)

def andMask (cache : SideCache) (w : Width) (t value mask : Expr) (lem : Name) : MetaM (Option Expr) := do
  let K := mkNatLit w.maskBits
  if let some m := mask.int? then
    if m < 0 then return none
    let k := (m + 1).toNat.log2
    unless (2 : Int) ^ k == m + 1 && k ≤ w.maskBits do return none
    let c : Expr := toExpr (m + 1)
    let args := #[t, value, mask, c, mkNatLit k, K]
    let mut pfs := #[]
    for h in ← hypsOf lem args do
      let some p ← closedProof? h | return none
      pfs := pfs.push p
    let pf := mkAppN (mkConst lem) (args ++ pfs)
    let some h ← side cache (mkAnd (← mkAppM ``LE.le #[toExpr (0 : Int), value]) (← mkAppM ``LT.lt #[value, c]))
      | return some pf
    return some (← mkEqTrans pf (mkApp3 (mkConst ``emod_of_bounds) value c h))
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    unless ty.isAppOfArity ``Eq 3 && (ty.getArg! 1).consumeMData == mask.consumeMData do continue
    let rhs := (ty.getArg! 2).consumeMData
    unless rhs.isAppOfArity ``HSub.hSub 6 && (rhs.getArg! 5).int? == some 1 do continue
    let p := (rhs.getArg! 4).consumeMData
    unless p.isAppOfArity ``HPow.hPow 6 && (p.getArg! 4).int? == some 2 do continue
    let k := p.getArg! 5
    unless (← whnfR (← inferType k)).isConstOf ``Nat do continue
    let c ← natPowOf k
    let args := #[t, value, mask, c, k, K]
    let hs ← hypsOf lem args
    let some hK ← closedProof? hs[0]! | continue
    let some hk ← side cache hs[1]! | continue
    return some (mkAppN (mkConst lem) (args ++ #[hK, hk, ← mkEqRefl c, d.toExpr]))
  return none

def shiftEq (cache : SideCache) (w : Width) (t op a n : Expr) : MetaM (Option Expr) := do
  let some (c, hc, hn) ← countFacts cache w n | return none
  match op with
  | .const ``BitOp.shl _ =>
    if a.int? == some 1 then
      let hs ← hypsOf ``wrap_shl_one #[t, n, c]
      if c.int?.isSome then
        let some hr ← closedProof? hs[2]! | return none
        return some (mkAppN (mkConst ``wrap_shl_one) #[t, n, c, hc, hn, hr])
      let K := w.maskBits - 1
      let hks ← hypsOf ``pow_toNat_le_max #[t, n, mkNatLit K]
      let some hK ← closedProof? hks[0]! | return none
      let some hle ← side cache hks[1]! | return none
      let hr := mkAppN (mkConst ``pow_toNat_le_max) #[t, n, mkNatLit K, hK, hle]
      return some (mkAppN (mkConst ``wrap_shl_one) #[t, n, c, hc, hn, hr])
    let some hr ← inRange cache w t (← mkAppM ``HMul.hMul #[a, c]) | return none
    return some (mkAppN (mkConst ``wrap_shl) #[t, a, n, c, hc, hn, hr])
  | .const ``BitOp.ashr _ =>
    let some ha ← inRange cache w t a | return none
    return some (mkAppN (mkConst ``wrap_ashr) #[t, a, n, c, hc, hn, ha])
  | .const ``BitOp.lshr _ =>
    let some ha ← side cache (mkAnd (← mkAppM ``LE.le #[toExpr (0 : Int), a]) (← mkAppM ``LE.le #[a, toExpr w.max]))
      | return none
    return some (mkAppN (mkConst ``wrap_lshr) #[t, a, n, c, hc, hn, ha])
  | _ => return none

def lowBits (cache : SideCache) (w : Width) (x : Expr) : MetaM (Option Nat) := do
  if let some v := x.int? then
    if v < 0 then return none
    return some (if v == 0 then 0 else v.toNat.log2 + 1)
  let below (k : Nat) : MetaM Bool := do
    return (← side cache (mkAnd (← mkAppM ``LE.le #[toExpr (0 : Int), x]) (← mkAppM ``LT.lt #[x, toExpr ((2 : Int) ^ k)]))).isSome
  unless ← below w.bits do return none
  let mut lo := 0
  let mut hi := w.bits
  while lo < hi do
    let mid := (lo + hi) / 2
    if ← below mid then hi := mid else lo := mid + 1
  return some hi

def runOf? (c : Int) : Option (Nat × Nat) := Id.run do
  if c ≤ 0 then return none
  let mut r := c.toNat
  let mut j := 0
  while r % 2 == 0 do
    r := r / 2
    j := j + 1
  let m := (r + 1).log2
  if 2 ^ m == r + 1 then return some (j, m) else return none

def orRun (cache : SideCache) (t a b : Expr) : MetaM (Option Expr) := do
  for (x, c, lem) in [(a, b, ``wrap_or_run), (b, a, ``wrap_or_run')] do
    let some v := c.int? | continue
    let some (j, m) := runOf? v | continue
    let args := #[t, x, c, toExpr ((2 : Int) ^ j), mkNatLit j, mkNatLit m]
    let hs ← hypsOf lem args
    let some hc ← closedProof? hs[0]! | continue
    let some hd ← closedProof? hs[1]! | continue
    let some hK ← closedProof? hs[2]! | continue
    let lim : Expr := toExpr ((2 : Int) ^ (j + m))
    let some ha ← side cache (mkAnd (← mkAppM ``LE.le #[toExpr (0 : Int), x]) (← mkAppM ``LT.lt #[x, lim])) | continue
    return some (mkAppN (mkConst lem) (args ++ #[hc, hd, hK, ha]))
  return none

def orEq (cache : SideCache) (w : Width) (t a b : Expr) : MetaM (Option Expr) := do
  for (high, low, lem) in [(a, b, ``wrap_or_add), (b, a, ``wrap_or_add')] do
    let some k ← lowBits cache w low | continue
    let args := #[t, high, low, toExpr ((2 : Int) ^ k), mkNatLit k]
    let hs ← hypsOf lem args
    let some hc ← closedProof? hs[0]! | continue
    let some hb ← side cache hs[2]! | continue
    let some ha ← side cache hs[1]! | continue
    let some hr ← side cache (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[high, low], toExpr w.max]) | continue
    return some (mkAppN (mkConst lem) (args ++ #[hc, ha, hb, hr]))
  orRun cache t a b

def bitEq? (cache : SideCache) (e : Expr) : MetaM (Option Expr) := do
  let t := e.getArg! 0
  let x := (e.getArg! 1).consumeMData
  let some w := width? t | return none
  if x.isAppOfArity ``BitOp.apply 4 && (x.getArg! 0).consumeMData == t.consumeMData then
    let op := (x.getArg! 1).consumeMData
    let a := x.getArg! 2
    let b := x.getArg! 3
    if op.isConstOf ``BitOp.and then
      if let some pf ← andMask cache w t a b ``wrap_and_low then return some pf
      return ← andMask cache w t b a ``wrap_and_low'
    if op.isConstOf ``BitOp.or then return ← orEq cache w t a b
    return ← shiftEq cache w t op a b
  if x.isAppOf ``BitOp.apply || x.isAppOf ``BitFn.apply then return none
  let some h ← inRange cache w t x | return none
  return some (mkApp3 (mkConst ``IntTy.wrap_eq_self) t x h)

def hasWrap (e : Expr) : Bool := (e.find? fun x => x.isAppOfArity ``IntTy.wrap 2).isSome

def wrapsIn (g : MVarId) : MetaM Bool := g.withContext do
  if hasWrap (← instantiateMVars (← g.getType)) then return true
  for d in ← getLCtx do
    if !d.isImplementationDetail && hasWrap (← instantiateMVars d.type) then return true
  return false

def bitConfig : Simp.Config :=
  { zeta := false, beta := false, eta := false, etaStruct := .none, iota := false, proj := false, decide := false,
    arith := false, dsimp := false, failIfUnchanged := false, implicitDefEqProofs := false, zetaUnused := false,
    zetaHave := false, letToHave := false, bitVecOfNat := false, warnExponents := false, congrConsts := false }

def bitSimp (cache : SideCache) (e : Expr) : MetaM Simp.Result := do
  let ctx ← Simp.mkContext bitConfig
  let post : Simp.Simproc := fun e => do
    unless e.isAppOfArity ``IntTy.wrap 2 && !e.hasLooseBVars do return .continue
    let some pf ← bitEq? cache e | return .continue
    let ty ← instantiateMVars (← inferType pf)
    return .visit { expr := ty.appArg!, proof? := some pf }
  return (← Simp.main e ctx (methods := { post })).1

def bitNorm (g : MVarId) (near : Bool := false) : MetaM (Option MVarId) := g.withContext do
  let cache : SideCache ← IO.mkRef {}
  let target ← instantiateMVars (← g.getType)
  let vars := (collectFVars {} target).fvarIds
  let rT ← if hasWrap target then bitSimp cache target else pure { expr := target }
  let mut news : Array Hypothesis := #[]
  let mut olds : Array FVarId := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless hasWrap ty do continue
    unless ← isProp ty do continue
    if near && !(collectFVars {} ty).fvarIds.any vars.contains then continue
    let r ← bitSimp cache ty
    if r.expr == ty then continue
    let value ← match r.proof? with
      | some pf => mkEqMP pf d.toExpr
      | none => pure d.toExpr
    news := news.push { userName := d.userName, type := r.expr, value }
    olds := olds.push d.fvarId
  if rT.expr == target && news.isEmpty then return none
  let g ← if rT.expr == target then pure g else applySimpResultToTarget g target rT
  let (_, g) ← g.assertHypotheses news
  return some (← g.tryClearMany olds)

partial def powTerms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let acc := if e.isAppOfArity ``HPow.hPow 6 && !e.hasLooseBVars && (e.getArg! 4).int? == some 2 &&
      (e.getArg! 5).nat?.isNone && (e.getArg! 0).isConstOf ``Int && (e.getArg! 1).isConstOf ``Nat &&
      !acc.contains e then acc.push e else acc
  match e with
  | .app f a => powTerms a (powTerms f acc)
  | .forallE _ t b _ | .lam _ t b _ => if b.hasLooseBVars then powTerms t acc else powTerms b (powTerms t acc)
  | .mdata _ b => powTerms b acc
  | _ => acc

def natBound (cache : SideCache) (e : Expr) (upper : Bool) : MetaM (Option (Nat × Expr)) := do
  let prop (K : Nat) : MetaM Expr := if upper then mkAppM ``LE.le #[e, mkNatLit K] else mkAppM ``LE.le #[mkNatLit K, e]
  let edge := if upper then 64 else 1
  let some h0 ← side cache (← prop edge) | return none
  unless upper do return some (edge, h0)
  let mut lo := 0
  let mut hi := edge
  let mut best := (edge, h0)
  while lo < hi do
    let mid := (lo + hi) / 2
    match ← side cache (← prop mid) with
    | some h =>
      best := (mid, h)
      hi := mid
    | none => lo := mid + 1
  return some best

def powFacts (g : MVarId) : MetaM MVarId := g.withContext do
  let cache : SideCache ← IO.mkRef {}
  let mut ts := powTerms (← instantiateMVars (← g.getType))
  for d in ← getLCtx do
    unless d.isImplementationDetail do ts := powTerms (← instantiateMVars d.type) ts
  let mut hs : Array Hypothesis := #[]
  for p in ts.extract 0 4 do
    let e := p.getArg! 5
    let pos := mkApp (mkConst ``two_pow_pos) e
    hs := hs.push { userName := `pow_fact, type := ← inferType pos, value := pos }
    if let some (K, h) ← natBound cache e true then
      let v : Expr := toExpr ((2 : Int) ^ K)
      if let some hv ← closedProof? (← mkEq (← natPowOf (mkNatLit K)) v) then
        let pf := mkAppN (mkConst ``two_pow_le_lit) #[e, mkNatLit K, v, h, hv]
        hs := hs.push { userName := `pow_fact, type := ← inferType pf, value := pf }
    if let some (K, h) ← natBound cache e false then
      let v : Expr := toExpr ((2 : Int) ^ K)
      if let some hv ← closedProof? (← mkEq (← natPowOf (mkNatLit K)) v) then
        let pf := mkAppN (mkConst ``lit_le_two_pow) #[e, mkNatLit K, v, h, hv]
        hs := hs.push { userName := `pow_fact, type := ← inferType pf, value := pf }
  let isDivMod (x : Expr) : Bool := (x.isAppOfArity ``HDiv.hDiv 6 || x.isAppOfArity ``HMod.hMod 6) &&
    (x.getArg! 0).isConstOf ``Int && ts.contains (x.getArg! 5) && !x.hasLooseBVars
  let mut ds := subterms (← instantiateMVars (← g.getType)) isDivMod
  for d in ← getLCtx do
    unless d.isImplementationDetail do ds := subterms (← instantiateMVars d.type) isDivMod ds
  for x in ds do
    let a := x.getArg! 4
    let k := (x.getArg! 5).getArg! 5
    if x.isAppOfArity ``HMod.hMod 6 then
      let pf := mkApp2 (mkConst ``emod_two_pow_bounds) a k
      hs := hs.push { userName := `pow_fact, type := ← inferType pf, value := pf }
    else if let some h ← side cache (← mkAppM ``LE.le #[toExpr (0 : Int), a]) then
      let pf := mkApp3 (mkConst ``ediv_two_pow_bounds) a k h
      hs := hs.push { userName := `pow_fact, type := ← inferType pf, value := pf }
  assertAll g hs

def orFacts (g : MVarId) : MetaM MVarId := g.withContext do
  let cache : SideCache ← IO.mkRef {}
  let isOr (x : Expr) : Bool := x.isAppOfArity ``IntTy.wrap 2 && !x.hasLooseBVars &&
    (x.getArg! 1).isAppOfArity ``BitOp.apply 4 && ((x.getArg! 1).getArg! 1).isConstOf ``BitOp.or &&
    (x.getArg! 0) == (x.getArg! 1).getArg! 0
  let mut ts := subterms (← instantiateMVars (← g.getType)) isOr
  for d in ← getLCtx do
    unless d.isImplementationDetail do ts := subterms (← instantiateMVars d.type) isOr ts
  let mut hs : Array Hypothesis := #[]
  for x in ts.extract 0 4 do
    let t := x.getArg! 0
    let some w := width? t | continue
    let a := (x.getArg! 1).getArg! 2
    let b := (x.getArg! 1).getArg! 3
    let args := #[t, a, b, mkNatLit w.maskBits]
    let some hK ← closedProof? (← hypsOf ``wrap_or_bounds args)[0]! | continue
    let lim : Expr := toExpr ((2 : Int) ^ w.maskBits)
    let some ha ← side cache (mkAnd (← mkAppM ``LE.le #[toExpr (0 : Int), a]) (← mkAppM ``LT.lt #[a, lim])) | continue
    let some hb ← side cache (mkAnd (← mkAppM ``LE.le #[toExpr (0 : Int), b]) (← mkAppM ``LT.lt #[b, lim])) | continue
    let pf := mkAppN (mkConst ``wrap_or_bounds) (args ++ #[hK, ha, hb])
    hs := hs.push { userName := `or_fact, type := ← inferType pf, value := pf }
  assertAll g hs

syntax (name := bitsTac) "vjl_bits" : tactic

@[tactic bitsTac] def evalBits : Tactic := fun _ => do
  let some g ← bitNorm (← getMainGoal) | throwError "vjl_bits: no machine operation to rewrite"
  replaceMainGoal [g]

end Vjl.Logic.Stage
