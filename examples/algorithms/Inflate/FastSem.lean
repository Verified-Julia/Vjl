import Inflate.Program
import Inflate.Refill

open Vjl Vjl.Logic

namespace Inflate

theorem idec_trunc (C S : List Int) (b : Nat) (n hi hi' : Nat) (h1 : hi' ≤ hi)
    (found : (idec C S b n hi).2 ≠ 0) (hm : (idec C S b n hi).2 ≤ hi') :
    idec C S b n hi' = idec C S b n hi := by
  rw [idec] at found hm
  conv_lhs => rw [idec]
  conv_rhs => rw [idec]
  by_cases hn : hi < n
  · rw [if_pos hn] at found; exact absurd rfl found
  rw [if_neg hn] at found hm ⊢
  by_cases hit : HitC C b n
  · rw [if_pos hit] at hm ⊢
    simp only at hm
    rw [if_neg (by lia), if_pos hit]
  · rw [if_neg hit] at found hm ⊢
    have hlen := idec_len C S b (n + 1) hi
    have hn1 : n + 1 ≤ hi' := by
      rcases hlen with h | h
      · rw [h] at found; exact absurd rfl found
      · lia
    rw [if_neg (by lia), if_neg hit]
    exact idec_trunc C S b (n + 1) hi hi' h1 found hm
termination_by hi + 1 - n
decreasing_by lia

theorem idec_agree (C S : List Int) (b b' : Nat) (hi k : Nat)
    (found : (idec C S b 1 hi).2 ≠ 0) (hk : (idec C S b 1 hi).2 ≤ k) (h15 : (idec C S b 1 hi).2 ≤ 15)
    (heq : b % 2 ^ k = b' % 2 ^ k) : idec C S b' 1 15 = idec C S b 1 hi := by
  have hlen := idec_len C S b 1 hi
  obtain ⟨m, hm⟩ : ∃ m : Nat, (idec C S b 1 hi).2 = m := by
    rcases hlen with h | h
    · rw [h] at found; exact absurd rfl found
    · exact ⟨(idec C S b 1 hi).2.toNat, by lia⟩
  have hmhi : m ≤ hi := by
    rcases hlen with h | h
    · rw [h] at found; exact absurd rfl found
    · lia
  have t1 := idec_trunc C S b 1 hi m hmhi found (by lia)
  have hdvd : 2 ^ m ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by lia)
  have hmod : b % 2 ^ m = b' % 2 ^ m := by
    rw [← Nat.mod_mod_of_dvd b hdvd, heq, Nat.mod_mod_of_dvd b' hdvd]
  have e1 : idec C S b' 1 m = idec C S b 1 m := by
    rw [← idec_mod C S b' 1 m m le_rfl, ← hmod, idec_mod C S b 1 m m le_rfl]
  have f' : (idec C S b' 1 m).2 ≠ 0 := by rw [e1, t1]; exact found
  rw [idec_extend C S b' 1 m 15 (by lia) f', e1, t1]

theorem window_low {d : List Int} {b i c : Int} (win : Window d b i c) (k : Nat) (hk : (k : Int) ≤ c) :
    b.toNat % 2 ^ k = streamBits d (8 * (i - 1) - c) k := by
  obtain ⟨W, h1, h2, h3⟩ := window_nat win
  rw [h3, streamBits_mod _ _ _ _ (by lia)]

theorem inv_congr {buf buf' old : List Int} {nin ip0 cnt0 op0 bb ip cnt op hdr lim : Int}
    (hinv : BlockLoop buf old nin ip0 cnt0 op0 bb ip cnt op hdr lim) (hn : 0 ≤ nin)
    (hl : buf'.length = buf.length) (ht : buf'.take (op - 1).toNat = buf.take (op - 1).toNat) :
    BlockLoop buf' old nin ip0 cnt0 op0 bb ip cnt op hdr lim := by
  obtain ⟨hlen, hlim, hin, hwin, hip, hop1, hop2, hrel⟩ := hinv
  have hin' : buf'.take nin.toNat = buf.take nin.toNat := by
    have a := congrArg (List.take nin.toNat) ht
    rw [List.take_take, List.take_take, Nat.min_eq_left (by lia)] at a
    exact a
  have hout : outOf buf' nin op = outOf buf nin op := by
    unfold outOf
    have a := congrArg (List.take (op - 1).toNat) (show buf' = buf' from rfl)
    rw [show (op - nin - 1).toNat = (op - 1).toNat - nin.toNat by lia, ← List.drop_take, ← List.drop_take, ht]
  exact ⟨by rw [hl, hlen], by rw [hl]; exact hlim, by rw [hin', hin], hwin, hip, hop1, by rw [hl]; exact hop2,
    by rw [hout]; exact hrel⟩

abbrev rL (LC LS : List Int) (bb : Nat) : Int × Int := idec LC LS bb 1 15

abbrev xL (LC LS : List Int) (bb : Nat) : Int := lextraL ((rL LC LS bb).1 - 257)

abbrev B2L (LC LS : List Int) (bb : Nat) : Nat := bb / 2 ^ (rL LC LS bb).2.toNat

abbrev rD (LC LS DC DS : List Int) (bb : Nat) : Int × Int := idec DC DS (B2L LC LS bb / 2 ^ (xL LC LS bb).toNat) 1 15

structure UniLit (LC LS : List Int) (bb : Nat) (e : Int) : Prop where
  nz : (rL LC LS bb).2 ≠ 0
  lit : (rL LC LS bb).1 < 256
  l1 : 1 ≤ (rL LC LS bb).2
  l11 : (rL LC LS bb).2 ≤ 11
  t_eq : e % 32 = (rL LC LS bb).2
  pre_eq : e / 256 % 64 = (rL LC LS bb).2
  byte_eq : e / 65536 % 256 = (rL LC LS bb).1
  nlit : e / 16777216 % 2 = 1
  len_eq : e / 33554432 % 512 = 0
  dist_eq : e / 1099511627776 = 1024
  low : 0 ≤ e
  high : e < 2 ^ 64

structure UniLD (LC LS DC DS : List Int) (bb : Nat) (e : Int) : Prop where
  nz : (rL LC LS bb).2 ≠ 0
  s0 : 257 ≤ (rL LC LS bb).1
  s1 : (rL LC LS bb).1 ≤ 285
  l1 : 1 ≤ (rL LC LS bb).2
  look : (rL LC LS bb).2 + xL LC LS bb ≤ 10
  dnz : (rD LC LS DC DS bb).2 ≠ 0
  d30 : (rD LC LS DC DS bb).1 < 30
  d0 : 0 ≤ (rD LC LS DC DS bb).1
  pre_eq : e / 256 % 64 = (rL LC LS bb).2 + xL LC LS bb + (rD LC LS DC DS bb).2
  t_eq : e % 32 = (rL LC LS bb).2 + xL LC LS bb + (rD LC LS DC DS bb).2 + dextraL (rD LC LS DC DS bb).1
  t22 : e % 32 ≤ 22
  len_eq : e / 33554432 % 512 =
    lbaseL ((rL LC LS bb).1 - 257) + ((B2L LC LS bb % 2 ^ (xL LC LS bb).toNat : Nat) : Int)
  dist_eq : e / 1099511627776 = dbaseL (rD LC LS DC DS bb).1
  nlit : e / 16777216 % 2 = 0
  byte_eq : e / 65536 % 256 = 0
  low : 0 ≤ e
  high : e < 2 ^ 64

theorem nat_mod_pow_div (a n k : Nat) (h : k ≤ n) : a % 2 ^ n / 2 ^ k = a / 2 ^ k % 2 ^ (n - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by lia⟩
  rw [Nat.add_sub_cancel_left, pow_add, Nat.mod_mul_right_div_self]

theorem idec_11 (C S : List Int) (b : Nat) (h : (idec C S (b % 2 ^ 11) 1 11).2 ≠ 0) :
    idec C S b 1 15 = idec C S (b % 2 ^ 11) 1 11 := by
  rw [idec_mod C S b 1 11 11 le_rfl] at h ⊢
  exact idec_extend C S b 1 11 15 (by lia) h

theorem mod32_le22 (D L E S y : Int) (h1 : 0 ≤ S + y) (h2 : S + y ≤ 22) :
    (D * 1099511627776 + (L + E) * 33554432 + (S * 257 + y)) % 32 ≤ 22 := by
  lia

theorem fuse_uniform (d : List Int) (h : Int) (littab distab litsorted litcount distsorted distcount : List Int)
    (htabs : BlockTabs d h littab distab litsorted litcount distsorted distcount) (bb : Nat)
    (hu : fuseU littab distab ((bb % 2048 : Nat) : Int) / 32768 % 2 = 0) :
    UniLit litcount litsorted bb (fuseU littab distab ((bb % 2048 : Nat) : Int)) ∨
      UniLD litcount litsorted distcount distsorted bb (fuseU littab distab ((bb % 2048 : Nat) : Int)) := by
  have ht2 : bb % 2048 < 2 ^ 11 := Nat.mod_lt _ (by norm_num)
  have htab := htabs.lit.tab_eq (bb % 2048) ht2
  have hv0 := idec_val litcount litsorted htabs.lit.sorted_sym (bb % 2048) 1 11
  have hlen0 := idec_len litcount litsorted (bb % 2048) 1 11
  have hf0 := tabE0_fields (idec litcount litsorted (bb % 2048) 1 11) (by rcases hv0 with h | h; left; exact h; right; lia)
  rw [← htab] at hf0
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7⟩ := hf0
  by_cases hz : (idec litcount litsorted (bb % 2048) 1 11).2 = 0
  · exfalso
    rw [fuseU, if_pos (by rw [f2, hz])] at hu
    norm_num at hu
  have hrL : rL litcount litsorted bb = idec litcount litsorted (bb % 2048) 1 11 :=
    idec_11 litcount litsorted bb (by rw [show (2 : Nat) ^ 11 = 2048 by norm_num]; exact hz)
  have hb : (0 ≤ (idec litcount litsorted (bb % 2048) 1 11).1 ∧ (idec litcount litsorted (bb % 2048) 1 11).1 < 320 ∧
      1 ≤ (idec litcount litsorted (bb % 2048) 1 11).2 ∧ (idec litcount litsorted (bb % 2048) 1 11).2 ≤ 11) := by
    rcases hv0 with h | h
    · rw [h] at hz; exact absurd rfl hz
    · exact h
  have e32 : littab⟦((bb % 2048 : Nat) : Int) + 1⟧ % 32 ≠ 0 := by rw [f2]; exact hz
  by_cases hlit : (idec litcount litsorted (bb % 2048) 1 11).1 < 256
  · left
    have h8 : littab⟦((bb % 2048 : Nat) : Int) + 1⟧ / 256 % 256 = 0 := (f3 hz).2 hlit
    have hd1 : littab⟦((bb % 2048 : Nat) : Int) + 1⟧ / 65536 % 256 = (idec litcount litsorted (bb % 2048) 1 11).1 := by
      rw [f4 hz hlit]; exact Int.emod_eq_of_lt hb.1 (by lia)
    rw [fuseU, if_neg e32, if_pos h8, fLit, hd1, f2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try rw [hrL]) <;> lia
  · have h8 : ¬littab⟦((bb % 2048 : Nat) : Int) + 1⟧ / 256 % 256 = 0 := fun h => hlit ((f3 hz).1 h)
    by_cases heob : (idec litcount litsorted (bb % 2048) 1 11).1 = 256
    · exfalso
      have h4 := f5 hz heob
      rw [fuseU, if_neg e32, if_neg h8, if_neg (by lia)] at hu
      lia
    by_cases hbad : 286 ≤ (idec litcount litsorted (bb % 2048) 1 11).1
    · exfalso
      have h4 := f6 hz hbad
      rw [fuseU, if_neg e32, if_neg h8, if_neg (by lia)] at hu
      lia
    obtain ⟨k1, kx, kb⟩ := f7 hz (by lia) (by lia)
    unfold ldX at kx
    by_cases hok : fOk littab⟦((bb % 2048 : Nat) : Int) + 1⟧ (fG distab littab⟦((bb % 2048 : Nat) : Int) + 1⟧ ((bb % 2048 : Nat) : Int))
    swap
    · exfalso
      rw [fuseU, if_neg e32, if_neg h8, if_pos k1, if_neg hok] at hu
      unfold fLen at hu
      lia
    right
    rw [fuseU, if_neg e32, if_neg h8, if_pos k1, if_pos hok]
    have hxb := lextra_bound ((idec litcount litsorted (bb % 2048) 1 11).1 - 257) (by lia) (by lia)
    have hlb := lbase_bound ((idec litcount litsorted (bb % 2048) 1 11).1 - 257) (by lia) (by lia)
    obtain ⟨l, hl⟩ : ∃ l : Nat, (idec litcount litsorted (bb % 2048) 1 11).2 = l := ⟨_, (Int.toNat_of_nonneg (by lia)).symm⟩
    obtain ⟨x, hx⟩ : ∃ x : Nat, lextraL ((idec litcount litsorted (bb % 2048) 1 11).1 - 257) = x :=
      ⟨_, (Int.toNat_of_nonneg hxb.1).symm⟩
    have e2 : littab⟦((bb % 2048 : Nat) : Int) + 1⟧ % 32 = l := by rw [f2, hl]
    have e3 : littab⟦((bb % 2048 : Nat) : Int) + 1⟧ / 1024 % 32 = x := by rw [kx, hx]
    have hj : ((bb % 2048 : Nat) : Int) / 2 ^ ((l : Int) + x).toNat % 256 = ((bb % 2048 / 2 ^ (l + x) % 256 : Nat) : Int) := by
      rw [show ((l : Int) + x).toNat = l + x by lia]; push_cast; rfl
    have hj8 : bb % 2048 / 2 ^ (l + x) % 256 < 2 ^ 8 := Nat.mod_lt _ (by norm_num)
    have htd := htabs.dist.tab_eq _ hj8
    have hv1 := idec_val distcount distsorted htabs.dist.sorted_sym (bb % 2048 / 2 ^ (l + x) % 256) 1 8
    have hf1 := tabE1_fields (idec distcount distsorted (bb % 2048 / 2 ^ (l + x) % 256) 1 8)
      (by rcases hv1 with h | h; left; exact h; right; lia)
    have hg : fG distab littab⟦((bb % 2048 : Nat) : Int) + 1⟧ ((bb % 2048 : Nat) : Int) =
        tabE 1 (idec distcount distsorted (bb % 2048 / 2 ^ (l + x) % 256) 1 8) := by
      unfold fG; rw [e2, e3, hj, htd]
    unfold fOk at hok
    rw [hg, e2, e3] at hok
    obtain ⟨g1, g2, g3, g4⟩ := hok
    obtain ⟨_, _, gm, gk, gd⟩ := hf1
    rw [gm] at g1 g3 g4
    have hk30 : (idec distcount distsorted (bb % 2048 / 2 ^ (l + x) % 256) 1 8).1 < 30 := by
      have := gk g1
      split_ifs at this with h <;> first | exact h | exact absurd this g2
    obtain ⟨gy, gb⟩ := gd g1 hk30
    rw [gy] at g4
    have hm : ∃ m : Nat, (idec distcount distsorted (bb % 2048 / 2 ^ (l + x) % 256) 1 8).2 = m := by
      rcases hv1 with h | h
      · rw [h] at g1; exact absurd rfl g1
      · exact ⟨_, (Int.toNat_of_nonneg (by lia)).symm⟩
    obtain ⟨m, hmeq⟩ := hm
    have hm8 : m ≤ 8 := by
      rcases hv1 with h | h
      · rw [h] at g1; exact absurd rfl g1
      · lia
    have hq : bb % 2048 / 2 ^ (l + x) = bb / 2 ^ (l + x) % 2 ^ (11 - (l + x)) := by
      rw [show (2048 : Nat) = 2 ^ 11 by norm_num, nat_mod_pow_div _ _ _ (by lia)]
    have hagree : (bb % 2048 / 2 ^ (l + x) % 256) % 2 ^ m = (bb / 2 ^ (l + x)) % 2 ^ m := by
      rw [hq, show (256 : Nat) = 2 ^ 8 by norm_num, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hm8),
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by lia))]
    have hrD := idec_agree distcount distsorted (bb % 2048 / 2 ^ (l + x) % 256) (bb / 2 ^ (l + x)) 8 m
      (by rw [hmeq]; lia) (by rw [hmeq]) (by rw [hmeq]; lia) hagree
    have hB : B2L litcount litsorted bb / 2 ^ (xL litcount litsorted bb).toNat = bb / 2 ^ (l + x) := by
      simp only [B2L, xL, rL, hrL, hl, hx, Int.toNat_natCast]
      rw [Nat.div_div_eq_div_mul, ← pow_add]
    have hrD' : rD litcount litsorted distcount distsorted bb = idec distcount distsorted (bb % 2048 / 2 ^ (l + x) % 256) 1 8 := by
      simp only [rD]; rw [hB, hrD]
    have hE : ((bb % 2048 : Nat) : Int) / 2 ^ (l : Int).toNat % 2 ^ (x : Int).toNat =
        ((B2L litcount litsorted bb % 2 ^ (xL litcount litsorted bb).toNat : Nat) : Int) := by
      simp only [B2L, xL, rL, hrL, hl, hx, Int.toNat_natCast]
      rw [show (2048 : Nat) = 2 ^ 11 by norm_num]
      have : bb % 2 ^ 11 / 2 ^ l % 2 ^ x = bb / 2 ^ l % 2 ^ x := by
        rw [nat_mod_pow_div _ _ _ (by lia), Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by lia))]
      rw [← this]; push_cast; rfl
    have hdb := dbase_bound (idec distcount distsorted (bb % 2048 / 2 ^ (l + x) % 256) 1 8).1 (by rcases hv1 with h | h; rw [h] at g1; exact absurd rfl g1; lia) (by lia)
    have hdx := dextra_bound (idec distcount distsorted (bb % 2048 / 2 ^ (l + x) % 256) 1 8).1 (by rcases hv1 with h | h; rw [h] at g1; exact absurd rfl g1; lia) (by lia)
    have hEb : ((B2L litcount litsorted bb % 2 ^ (xL litcount litsorted bb).toNat : Nat) : Int) < 32 := by
      have h1 := Nat.mod_lt (B2L litcount litsorted bb) (show 0 < 2 ^ (xL litcount litsorted bb).toNat by positivity)
      have h2 : 2 ^ (xL litcount litsorted bb).toNat ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by simp only [xL, rL, hrL]; lia)
      have h3 : (B2L litcount litsorted bb % 2 ^ (xL litcount litsorted bb).toNat : Nat) < 32 := by lia
      exact_mod_cast h3
    have hm0 : 0 ≤ (idec distcount distsorted (bb % 2048 / 2 ^ (l + x) % 256) 1 8).2 := by rw [hmeq]; positivity
    unfold fLD
    rw [hg, e2, e3, hE, gm, gy, gb, kb]
    simp only [show ((l : Int) + x).toNat = l + x by lia] at *
    have g4' := g4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, mod32_le22 _ _ _ _ _ (by lia) g4', ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try simp only [hrL, hrD', xL, rL, B2L] at *) <;> (try rw [hrL]) <;> (try rw [hrD']) <;>
      first | lia | (simp only [hrL, hl]; lia) | skip

structure LenEnt (LC LS : List Int) (bb : Nat) (e : Int) : Prop where
  nz : (rL LC LS bb).2 ≠ 0
  s0 : 257 ≤ (rL LC LS bb).1
  s1 : (rL LC LS bb).1 ≤ 285
  l1 : 1 ≤ (rL LC LS bb).2
  l11 : (rL LC LS bb).2 ≤ 11
  l_eq : e % 32 = (rL LC LS bb).2
  x_eq : e / 65536 % 32 = xL LC LS bb
  base_eq : e / 1099511627776 = lbaseL ((rL LC LS bb).1 - 257)
  low : 0 ≤ e
  high : e < 2 ^ 64

theorem fuse_len (d : List Int) (h : Int) (littab distab litsorted litcount distsorted distcount : List Int)
    (htabs : BlockTabs d h littab distab litsorted litcount distsorted distcount) (bb : Nat)
    (h15 : fuseU littab distab ((bb % 2048 : Nat) : Int) / 32768 % 2 = 1)
    (h14 : fuseU littab distab ((bb % 2048 : Nat) : Int) / 16384 % 2 = 1) :
    LenEnt litcount litsorted bb (fuseU littab distab ((bb % 2048 : Nat) : Int)) := by
  have ht2 : bb % 2048 < 2 ^ 11 := Nat.mod_lt _ (by norm_num)
  have htab := htabs.lit.tab_eq (bb % 2048) ht2
  have hv0 := idec_val litcount litsorted htabs.lit.sorted_sym (bb % 2048) 1 11
  have hf0 := tabE0_fields (idec litcount litsorted (bb % 2048) 1 11) (by rcases hv0 with h | h; left; exact h; right; lia)
  rw [← htab] at hf0
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7⟩ := hf0
  by_cases hz : (idec litcount litsorted (bb % 2048) 1 11).2 = 0
  · exfalso
    rw [fuseU, if_pos (by rw [f2, hz])] at h14
    norm_num at h14
  have hrL : rL litcount litsorted bb = idec litcount litsorted (bb % 2048) 1 11 :=
    idec_11 litcount litsorted bb (by rw [show (2 : Nat) ^ 11 = 2048 by norm_num]; exact hz)
  have hb : (0 ≤ (idec litcount litsorted (bb % 2048) 1 11).1 ∧ (idec litcount litsorted (bb % 2048) 1 11).1 < 320 ∧
      1 ≤ (idec litcount litsorted (bb % 2048) 1 11).2 ∧ (idec litcount litsorted (bb % 2048) 1 11).2 ≤ 11) := by
    rcases hv0 with h | h
    · rw [h] at hz; exact absurd rfl hz
    · exact h
  have e32 : littab⟦((bb % 2048 : Nat) : Int) + 1⟧ % 32 ≠ 0 := by rw [f2]; exact hz
  by_cases hlit : (idec litcount litsorted (bb % 2048) 1 11).1 < 256
  · exfalso
    have h8 : littab⟦((bb % 2048 : Nat) : Int) + 1⟧ / 256 % 256 = 0 := (f3 hz).2 hlit
    have hd1 : littab⟦((bb % 2048 : Nat) : Int) + 1⟧ / 65536 % 256 = (idec litcount litsorted (bb % 2048) 1 11).1 := by
      rw [f4 hz hlit]; exact Int.emod_eq_of_lt hb.1 (by lia)
    rw [fuseU, if_neg e32, if_pos h8, fLit, hd1, f2] at h15
    lia
  have h8 : ¬littab⟦((bb % 2048 : Nat) : Int) + 1⟧ / 256 % 256 = 0 := fun h => hlit ((f3 hz).1 h)
  by_cases heob : (idec litcount litsorted (bb % 2048) 1 11).1 = 256
  · exfalso
    have h4 := f5 hz heob
    rw [fuseU, if_neg e32, if_neg h8, if_neg (by lia)] at h14
    lia
  by_cases hbad : 286 ≤ (idec litcount litsorted (bb % 2048) 1 11).1
  · exfalso
    have h4 := f6 hz hbad
    rw [fuseU, if_neg e32, if_neg h8, if_neg (by lia)] at h14
    lia
  obtain ⟨k1, kx, kb⟩ := f7 hz (by lia) (by lia)
  unfold ldX at kx
  have hxb := lextra_bound ((idec litcount litsorted (bb % 2048) 1 11).1 - 257) (by lia) (by lia)
  have hlb := lbase_bound ((idec litcount litsorted (bb % 2048) 1 11).1 - 257) (by lia) (by lia)
  by_cases hok : fOk littab⟦((bb % 2048 : Nat) : Int) + 1⟧ (fG distab littab⟦((bb % 2048 : Nat) : Int) + 1⟧ ((bb % 2048 : Nat) : Int))
  · exfalso
    rw [fuseU, if_neg e32, if_neg h8, if_pos k1, if_pos hok] at h15
    unfold fLD at h15
    unfold fOk at hok
    have g0 : 0 ≤ fG distab littab⟦((bb % 2048 : Nat) : Int) + 1⟧ ((bb % 2048 : Nat) : Int) / 1024 % 32 :=
      Int.emod_nonneg _ (by norm_num)
    have g1 : 0 ≤ fG distab littab⟦((bb % 2048 : Nat) : Int) + 1⟧ ((bb % 2048 : Nat) : Int) % 32 :=
      Int.emod_nonneg _ (by norm_num)
    have hE0 : 0 ≤ ((bb % 2048 : Nat) : Int) / 2 ^ (littab⟦((bb % 2048 : Nat) : Int) + 1⟧ % 32).toNat %
        2 ^ (littab⟦((bb % 2048 : Nat) : Int) + 1⟧ / 1024 % 32).toNat := Int.emod_nonneg _ (by positivity)
    lia
  rw [fuseU, if_neg e32, if_neg h8, if_pos k1, if_neg hok, fLen, kb, kx]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [xL]) <;> (try rw [hrL]) <;> lia

theorem take_set_prefix (buf : List Int) (op v k : Int) (hk : k ≤ op - 1) (h1 : 1 ≤ op) :
    (buf⟦op ↦ v⟧).take k.toNat = buf.take k.toNat := by
  rw [take_iset_of_lt _ _ _ _ (by lia)]

theorem uni_entry {buf old : List Int} {nin ip0 cnt0 op0 bb ip cnt op hdr : Int}
    {littab distab litsorted litcount distsorted distcount : List Int}
    (htabs : BlockTabs (old.take nin.toNat) hdr littab distab litsorted litcount distsorted distcount)
    (hinv : BlockLoop buf old nin ip0 cnt0 op0 bb ip cnt op hdr buf.length)
    (hn : 0 ≤ nin) (hnl : nin ≤ old.length) (hp0 : 0 ≤ 8 * (ip0 - 1) - cnt0) (hc : 34 ≤ cnt)
    (hop : nin + 1025 ≤ op) (hopl : op + 300 ≤ buf.length)
    (e : Int) (he : e = fuseU littab distab ((bb.toNat % 2048 : Nat) : Int)) (hu : e / 32768 % 2 = 0)
    (buf2 : List Int)
    (hb2l : buf2.length = (buf⟦op ↦ e / 65536 % 256⟧).length)
    (hchk : ¬(op + e / 16777216 % 2 - nin - 1 <
      e / 1099511627776 + ((bb.toNat % 2 ^ (e % 32).toNat / 2 ^ (e / 256 % 64).toNat : Nat) : Int)))
    (hb2 : buf2.take (op + e / 16777216 % 2 - 1 + e / 33554432 % 512).toNat =
      lzc ((buf⟦op ↦ e / 65536 % 256⟧).take (op + e / 16777216 % 2 - 1).toNat)
        (e / 1099511627776 + ((bb.toNat % 2 ^ (e % 32).toNat / 2 ^ (e / 256 % 64).toNat : Nat) : Int))
        (e / 33554432 % 512).toNat) :
    BlockLoop buf2 old nin ip0 cnt0 op0 ((bb.toNat / 2 ^ (e % 32).toNat : Nat) : Int) ip (cnt - e % 32)
      (op + e / 16777216 % 2 + e / 33554432 % 512) hdr buf2.length ∧
      1 ≤ e % 32 ∧ e % 32 ≤ 22 ∧ 0 ≤ e / 33554432 % 512 ∧ e / 33554432 % 512 ≤ 289 ∧
      0 ≤ e / 16777216 % 2 ∧ e / 16777216 % 2 ≤ 1 := by
  have hlim := hinv.lim_eq
  have hlen0 := hinv.len
  rcases fuse_uniform _ _ _ _ _ _ _ _ htabs bb.toNat (by rw [← he]; exact hu) with L | D
  · rw [← he] at L
    have hz : ((bb.toNat % 2 ^ (e % 32).toNat / 2 ^ (e / 256 % 64).toNat : Nat) : Int) = 0 := by
      rw [L.t_eq, L.pre_eq, Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))]; rfl
    rw [hz, L.nlit, L.len_eq, L.dist_eq, L.byte_eq] at *
    rw [L.t_eq]
    have A := inv_lit htabs hinv hn hnl hp0 (by lia) (by lia) L.nz L.lit
    have hl1 : (buf⟦op ↦ (idec litcount litsorted bb.toNat 1 15).1⟧).length = buf.length := by rw [length_iset]
    have hb2' : buf2.take (op + 1 - 1).toNat = (buf⟦op ↦ (idec litcount litsorted bb.toNat 1 15).1⟧).take (op + 1 - 1).toNat := by
      have := hb2
      simp only [add_zero, Int.toNat_zero, lzc] at this
      exact this
    have B := inv_congr A hn (by simp only [hb2l, length_iset]) hb2'
    refine ⟨?_, by have := L.l1; lia, by have := L.l11; lia, by lia, by lia, by lia, by lia⟩
    rw [add_zero, show buf2.length = buf.length by rw [hb2l, length_iset]]
    exact B
  · rw [← he] at D
    have hxb := lextra_bound ((rL litcount litsorted bb.toNat).1 - 257) (by have := D.s0; lia) (by have := D.s1; lia)
    have hdb := dbase_bound (rD litcount litsorted distcount distsorted bb.toNat).1 D.d0 (by have := D.d30; lia)
    have hdx := dextra_bound (rD litcount litsorted distcount distsorted bb.toNat).1 D.d0 (by have := D.d30; lia)
    have hlb := lbase_bound ((rL litcount litsorted bb.toNat).1 - 257) (by have := D.s0; lia) (by have := D.s1; lia)
    have hv' := idec_val distcount distsorted htabs.dist.sorted_sym
      (B2L litcount litsorted bb.toNat / 2 ^ (xL litcount litsorted bb.toNat).toNat) 1 15
    have hr2 : 1 ≤ (rD litcount litsorted distcount distsorted bb.toNat).2 ∧
        (rD litcount litsorted distcount distsorted bb.toNat).2 ≤ 15 := by
      rcases hv' with h | h
      · have := D.dnz; simp only [rD] at this; rw [h] at this; exact absurd rfl this
      · exact ⟨h.2.2.1, h.2.2.2⟩
    have hEb : ((B2L litcount litsorted bb.toNat % 2 ^ (xL litcount litsorted bb.toNat).toNat : Nat) : Int) < 32 := by
      have h1 := Nat.mod_lt (B2L litcount litsorted bb.toNat) (show 0 < 2 ^ (xL litcount litsorted bb.toNat).toNat by positivity)
      have h2 : 2 ^ (xL litcount litsorted bb.toNat).toNat ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by lia)
      have h3 : (B2L litcount litsorted bb.toNat % 2 ^ (xL litcount litsorted bb.toNat).toNat : Nat) < 32 := by lia
      exact_mod_cast h3
    have nA : 0 ≤ (rL litcount litsorted bb.toNat).2 := by have := D.l1; lia
    have nB : 0 ≤ xL litcount litsorted bb.toNat := hxb.1
    have nC : 0 ≤ (rD litcount litsorted distcount distsorted bb.toNat).2 := by lia
    have nY : 0 ≤ dextraL (rD litcount litsorted distcount distsorted bb.toNat).1 := hdx.1
    have hdist : ((bb.toNat % 2 ^ (e % 32).toNat / 2 ^ (e / 256 % 64).toNat : Nat) : Int) =
        ((B2L litcount litsorted bb.toNat / 2 ^ (xL litcount litsorted bb.toNat).toNat /
          2 ^ (rD litcount litsorted distcount distsorted bb.toNat).2.toNat %
          2 ^ (dextraL (rD litcount litsorted distcount distsorted bb.toNat).1).toNat : Nat) : Int) := by
      rw [D.t_eq, D.pre_eq]
      congr 1
      simp only [B2L]
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add,
        show (rL litcount litsorted bb.toNat).2 + xL litcount litsorted bb.toNat +
            (rD litcount litsorted distcount distsorted bb.toNat).2 + dextraL (rD litcount litsorted distcount distsorted bb.toNat).1 =
          ((rL litcount litsorted bb.toNat).2 + xL litcount litsorted bb.toNat +
            (rD litcount litsorted distcount distsorted bb.toNat).2) + dextraL (rD litcount litsorted distcount distsorted bb.toNat).1 from rfl]
      rw [show ((rL litcount litsorted bb.toNat).2 + xL litcount litsorted bb.toNat +
            (rD litcount litsorted distcount distsorted bb.toNat).2 + dextraL (rD litcount litsorted distcount distsorted bb.toNat).1).toNat =
          ((rL litcount litsorted bb.toNat).2 + xL litcount litsorted bb.toNat +
            (rD litcount litsorted distcount distsorted bb.toNat).2).toNat + (dextraL (rD litcount litsorted distcount distsorted bb.toNat).1).toNat by lia,
        nat_mod_pow_div _ _ _ (by lia), Nat.add_sub_cancel_left,
        show ((rL litcount litsorted bb.toNat).2 + xL litcount litsorted bb.toNat +
            (rD litcount litsorted distcount distsorted bb.toNat).2).toNat =
          (rL litcount litsorted bb.toNat).2.toNat + (xL litcount litsorted bb.toNat).toNat +
            (rD litcount litsorted distcount distsorted bb.toNat).2.toNat by lia, Nat.add_assoc]
    rw [hdist, D.nlit, D.dist_eq] at hchk
    rw [hdist, D.nlit, D.len_eq, D.dist_eq, D.byte_eq] at hb2
    rw [D.byte_eq] at hb2l
    rw [D.nlit, D.len_eq]
    simp only [add_zero] at hchk hb2 ⊢
    have hb2'' := hb2
    rw [take_set_prefix _ _ _ _ (by lia) (by lia)] at hb2''
    have M := inv_match_gen htabs hinv hn hnl hp0 (by lia) (rL litcount litsorted bb.toNat) rfl D.nz D.s0 D.s1
      (by have := D.look; lia) (B2L litcount litsorted bb.toNat) rfl (rD litcount litsorted distcount distsorted bb.toNat) rfl
      ⟨D.dnz, D.d30⟩ (by have := D.t22; have := D.t_eq; lia) _ rfl _ rfl (by lia) (by lia)
      (by rw [hb2l, length_iset]) hb2''
    have ebb : B2L litcount litsorted bb.toNat / 2 ^ (xL litcount litsorted bb.toNat + (rD litcount litsorted distcount distsorted bb.toNat).2 +
        dextraL (rD litcount litsorted distcount distsorted bb.toNat).1).toNat = bb.toNat / 2 ^ (e % 32).toNat := by
      rw [D.t_eq]
      simp only [B2L]
      rw [Nat.div_div_eq_div_mul, ← pow_add]
      congr 2
      lia
    rw [ebb] at M
    refine ⟨?_, by have := D.l1; have := D.t_eq; lia, D.t22, by lia, by lia, by lia, by lia⟩
    rw [show cnt - e % 32 = cnt - (rL litcount litsorted bb.toNat).2 - (xL litcount litsorted bb.toNat +
        (rD litcount litsorted distcount distsorted bb.toNat).2 + dextraL (rD litcount litsorted distcount distsorted bb.toNat).1) by
      rw [D.t_eq]; ring]
    rw [show buf2.length = buf.length by rw [hb2l, length_iset]]
    exact M

theorem uni_fail {buf old : List Int} {nin ip0 cnt0 op0 bb ip cnt op hdr : Int}
    {littab distab litsorted litcount distsorted distcount : List Int}
    (htabs : BlockTabs (old.take nin.toNat) hdr littab distab litsorted litcount distsorted distcount)
    (hinv : BlockLoop buf old nin ip0 cnt0 op0 bb ip cnt op hdr buf.length)
    (hn : 0 ≤ nin) (hnl : nin ≤ old.length) (hp0 : 0 ≤ 8 * (ip0 - 1) - cnt0) (hc : 34 ≤ cnt)
    (hop : nin + 1025 ≤ op)
    (e : Int) (he : e = fuseU littab distab ((bb.toNat % 2048 : Nat) : Int)) (hu : e / 32768 % 2 = 0)
    (hchk : op + e / 16777216 % 2 - nin - 1 <
      e / 1099511627776 + ((bb.toNat % 2 ^ (e % 32).toNat / 2 ^ (e / 256 % 64).toNat : Nat) : Int)) :
    Fails (old.take nin.toNat) nin (buf.length - nin) (8 * (ip0 - 1) - cnt0) hdr (outOf old nin op0) := by
  rcases fuse_uniform _ _ _ _ _ _ _ _ htabs bb.toNat (by rw [← he]; exact hu) with L | D
  · rw [← he] at L
    have hz : ((bb.toNat % 2 ^ (e % 32).toNat / 2 ^ (e / 256 % 64).toNat : Nat) : Int) = 0 := by
      rw [L.t_eq, L.pre_eq, Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))]; rfl
    rw [hz, L.nlit, L.dist_eq] at hchk
    lia
  · rw [← he] at D
    have hxb := lextra_bound ((rL litcount litsorted bb.toNat).1 - 257) (by have := D.s0; lia) (by have := D.s1; lia)
    have hdb := dbase_bound (rD litcount litsorted distcount distsorted bb.toNat).1 D.d0 (by have := D.d30; lia)
    have hdx := dextra_bound (rD litcount litsorted distcount distsorted bb.toNat).1 D.d0 (by have := D.d30; lia)
    have hlb := lbase_bound ((rL litcount litsorted bb.toNat).1 - 257) (by have := D.s0; lia) (by have := D.s1; lia)
    have hv' := idec_val distcount distsorted htabs.dist.sorted_sym
      (B2L litcount litsorted bb.toNat / 2 ^ (xL litcount litsorted bb.toNat).toNat) 1 15
    have hr2 : 1 ≤ (rD litcount litsorted distcount distsorted bb.toNat).2 ∧
        (rD litcount litsorted distcount distsorted bb.toNat).2 ≤ 15 := by
      rcases hv' with h | h
      · have := D.dnz; simp only [rD] at this; rw [h] at this; exact absurd rfl this
      · exact ⟨h.2.2.1, h.2.2.2⟩
    have hEb : ((B2L litcount litsorted bb.toNat % 2 ^ (xL litcount litsorted bb.toNat).toNat : Nat) : Int) < 32 := by
      have h1 := Nat.mod_lt (B2L litcount litsorted bb.toNat) (show 0 < 2 ^ (xL litcount litsorted bb.toNat).toNat by positivity)
      have h2 : 2 ^ (xL litcount litsorted bb.toNat).toNat ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by lia)
      have h3 : (B2L litcount litsorted bb.toNat % 2 ^ (xL litcount litsorted bb.toNat).toNat : Nat) < 32 := by lia
      exact_mod_cast h3
    have nA : 0 ≤ (rL litcount litsorted bb.toNat).2 := by have := D.l1; lia
    have nB : 0 ≤ xL litcount litsorted bb.toNat := hxb.1
    have nC : 0 ≤ (rD litcount litsorted distcount distsorted bb.toNat).2 := by lia
    have nY : 0 ≤ dextraL (rD litcount litsorted distcount distsorted bb.toNat).1 := hdx.1
    have hdist : ((bb.toNat % 2 ^ (e % 32).toNat / 2 ^ (e / 256 % 64).toNat : Nat) : Int) =
        ((B2L litcount litsorted bb.toNat / 2 ^ (xL litcount litsorted bb.toNat).toNat /
          2 ^ (rD litcount litsorted distcount distsorted bb.toNat).2.toNat %
          2 ^ (dextraL (rD litcount litsorted distcount distsorted bb.toNat).1).toNat : Nat) : Int) := by
      rw [D.t_eq, D.pre_eq]
      congr 1
      simp only [B2L]
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add,
        show (rL litcount litsorted bb.toNat).2 + xL litcount litsorted bb.toNat +
            (rD litcount litsorted distcount distsorted bb.toNat).2 + dextraL (rD litcount litsorted distcount distsorted bb.toNat).1 =
          ((rL litcount litsorted bb.toNat).2 + xL litcount litsorted bb.toNat +
            (rD litcount litsorted distcount distsorted bb.toNat).2) + dextraL (rD litcount litsorted distcount distsorted bb.toNat).1 from rfl]
      rw [show ((rL litcount litsorted bb.toNat).2 + xL litcount litsorted bb.toNat +
            (rD litcount litsorted distcount distsorted bb.toNat).2 + dextraL (rD litcount litsorted distcount distsorted bb.toNat).1).toNat =
          ((rL litcount litsorted bb.toNat).2 + xL litcount litsorted bb.toNat +
            (rD litcount litsorted distcount distsorted bb.toNat).2).toNat + (dextraL (rD litcount litsorted distcount distsorted bb.toNat).1).toNat by lia,
        nat_mod_pow_div _ _ _ (by lia), Nat.add_sub_cancel_left,
        show ((rL litcount litsorted bb.toNat).2 + xL litcount litsorted bb.toNat +
            (rD litcount litsorted distcount distsorted bb.toNat).2).toNat =
          (rL litcount litsorted bb.toNat).2.toNat + (xL litcount litsorted bb.toNat).toNat +
            (rD litcount litsorted distcount distsorted bb.toNat).2.toNat by lia, Nat.add_assoc]
    rw [hdist, D.nlit, D.dist_eq] at hchk
    obtain ⟨hlen0, hlim, hin, hwin, hip, hop1, hop2, hrel⟩ := hinv
    have hd : ((old.take nin.toNat).length : Int) = nin := length_take_toNat old nin hn hnl
    have ho := outOf_len buf nin op hn hop1 hop2
    have sm := step_match htabs.hh hd litcount litsorted htabs.lit_canon htabs.lit.sorted_sym distcount distsorted
      htabs.dist_canon htabs.dist.sorted_sym (cap := buf.length - nin) hwin (by lia) hp0 hrel
      (rL litcount litsorted bb.toNat) rfl D.nz D.s0 D.s1 (by have := D.look; lia) (B2L litcount litsorted bb.toNat) rfl
      (rD litcount litsorted distcount distsorted bb.toNat) rfl (fun _ _ => by have := D.t22; have := D.t_eq; lia)
      _ rfl _ rfl
    exact (sm.1 ⟨D.dnz, D.d30⟩).2.1 (by lia)

theorem lshr_u64i (x k : Int) (h0 : 0 ≤ x) (h : x < 2 ^ 64) (hk0 : 0 ≤ k) (hk : k < 64) :
    IntTy.u64.wrap (BitOp.apply .u64 .lshr x k) = x / 2 ^ k.toNat := by
  rw [lshr_u64 _ _ h0 h hk0 hk]
  rw [show x = ((x.toNat : Nat) : Int) by lia]
  push_cast
  rw [Int.toNat_natCast]

theorem and_u64i (x : Int) (h0 : 0 ≤ x) (h : x < 2 ^ 64) (k : Nat) (hk : k ≤ 64) (m : Int) (hm : m = 2 ^ k - 1) :
    IntTy.u64.wrap (BitOp.apply .u64 .and x m) = x % 2 ^ k := by
  rw [hm, and_low_u64 _ h0 h k hk]

theorem u64_ent (e : Int) (h0 : 0 ≤ e) (h : e < 2 ^ 64) :
    IntTy.u64.wrap (BitOp.apply .u64 .lshr e 15) = e / 32768 ∧
    IntTy.u64.wrap (BitOp.apply .u64 .and (e / 32768) 1) = e / 32768 % 2 ∧
    IntTy.u64.wrap (BitOp.apply .u64 .lshr e 14) = e / 16384 ∧
    IntTy.u64.wrap (BitOp.apply .u64 .and (e / 16384) 1) = e / 16384 % 2 ∧
    IntTy.u64.wrap (BitOp.apply .u64 .and e 31) = e % 32 ∧
    IntTy.u64.wrap (BitOp.apply .u64 .lshr e 8) = e / 256 ∧
    IntTy.u64.wrap (BitOp.apply .u64 .and (e / 256) 63) = e / 256 % 64 ∧
    IntTy.u64.wrap (BitOp.apply .u64 .lshr e 40) = e / 1099511627776 ∧
    IntTy.u64.wrap (BitOp.apply .u64 .lshr e 25) = e / 33554432 ∧
    IntTy.u64.wrap (BitOp.apply .u64 .and (e / 33554432) 511) = e / 33554432 % 512 ∧
    IntTy.u64.wrap (BitOp.apply .u64 .lshr e 24) = e / 16777216 ∧
    IntTy.u64.wrap (BitOp.apply .u64 .and (e / 16777216) 1) = e / 16777216 % 2 ∧
    IntTy.u64.wrap (BitOp.apply .u64 .lshr e 16) = e / 65536 ∧
    IntTy.u8.wrap (e / 65536) = e / 65536 % 256 ∧
    IntTy.u64.wrap (BitOp.apply .u64 .and (e / 65536) 31) = e / 65536 % 32 := by
  have d : ∀ c : Int, 0 < c → 0 ≤ e / c ∧ e / c < 2 ^ 64 := fun c hc =>
    ⟨Int.ediv_nonneg h0 hc.le, lt_of_le_of_lt (Int.ediv_le_self _ h0) h⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lshr_u64i _ _ h0 h (by lia) (by lia)]; rfl
  · rw [and_u64i _ (d 32768 (by lia)).1 (d 32768 (by lia)).2 1 (by lia) 1 (by norm_num)]; rfl
  · rw [lshr_u64i _ _ h0 h (by lia) (by lia)]; rfl
  · rw [and_u64i _ (d 16384 (by lia)).1 (d 16384 (by lia)).2 1 (by lia) 1 (by norm_num)]; rfl
  · rw [and_u64i _ h0 h 5 (by lia) 31 (by norm_num)]; rfl
  · rw [lshr_u64i _ _ h0 h (by lia) (by lia)]; rfl
  · rw [and_u64i _ (d 256 (by lia)).1 (d 256 (by lia)).2 6 (by lia) 63 (by norm_num)]; rfl
  · rw [lshr_u64i _ _ h0 h (by lia) (by lia)]; rfl
  · rw [lshr_u64i _ _ h0 h (by lia) (by lia)]; rfl
  · rw [and_u64i _ (d 33554432 (by lia)).1 (d 33554432 (by lia)).2 9 (by lia) 511 (by norm_num)]; rfl
  · rw [lshr_u64i _ _ h0 h (by lia) (by lia)]; rfl
  · rw [and_u64i _ (d 16777216 (by lia)).1 (d 16777216 (by lia)).2 1 (by lia) 1 (by norm_num)]; rfl
  · rw [lshr_u64i _ _ h0 h (by lia) (by lia)]; rfl
  · rw [u8_mod]
  · rw [and_u64i _ (d 65536 (by lia)).1 (d 65536 (by lia)).2 5 (by lia) 31 (by norm_num)]; rfl

theorem u64_bb (bb t pre : Int) (h0 : 0 ≤ bb) (h : bb < 2 ^ 64) (ht0 : 0 ≤ t) (ht : t < 32) (hp0 : 0 ≤ pre)
    (hp : pre < 64) :
    IntTy.u64.wrap (BitOp.apply .u64 .lshr
      (IntTy.u64.wrap (BitOp.apply .u64 .and bb (IntTy.u64.wrap (IntTy.u64.wrap (BitOp.apply .u64 .shl 1 (IntTy.u8.wrap t)) - 1))))
      (IntTy.u8.wrap pre)) = ((bb.toNat % 2 ^ t.toNat / 2 ^ pre.toNat : Nat) : Int) ∧
    IntTy.u64.wrap (BitOp.apply .u64 .lshr bb (IntTy.u8.wrap t)) = ((bb.toNat / 2 ^ t.toNat : Nat) : Int) := by
  have hpt : (2 : Int) ^ t.toNat ≤ 2 ^ 64 := pow_le_pow_right₀ (by norm_num) (by lia)
  have hm : 0 ≤ bb % 2 ^ t.toNat ∧ bb % 2 ^ t.toNat < 2 ^ 64 :=
    ⟨Int.emod_nonneg _ (by positivity), lt_of_lt_of_le (Int.emod_lt_of_pos _ (by positivity)) hpt⟩
  have hp1 : (1 : Int) ≤ 2 ^ t.toNat := one_le_pow₀ (by norm_num)
  have hmask : IntTy.u64.InRange ((2 : Int) ^ t.toNat - 1) := by
    change (0 : Int) ≤ _ ∧ _ ≤ 2 ^ 64 - 1
    lia
  refine ⟨?_, lshr_b bb t h0 h ht0 (by lia)⟩
  rw [shl1_u64 t ht0 (by lia), IntTy.wrap_eq_self hmask, and_u64i _ h0 h t.toNat (by lia) _ rfl, lshr_b _ _ hm.1 hm.2 hp0 hp]
  congr 2
  rw [show bb = ((bb.toNat : Nat) : Int) by lia]
  push_cast
  rw [Int.toNat_natCast]
  exact_mod_cast rfl

theorem u64_idx (n : Nat) (h : n < 2 ^ 64) :
    IntTy.u64.wrap (BitOp.apply .u64 .and ((n : Nat) : Int) 2047) = ((n % 2048 : Nat) : Int) := by
  rw [and_u64i _ (by lia) (by exact_mod_cast h) 11 (by lia) 2047 (by norm_num)]
  push_cast
  rfl

theorem run_refill {buf old : List Int} {nin ip0 cnt0 op0 ip cnt op hdr res : Int} {B : Nat}
    (hinv : BlockLoop buf old nin ip0 cnt0 op0 (B : Int) ip cnt op hdr buf.length)
    (hn : 0 ≤ nin) (hnl : nin ≤ buf.length) (hc : 0 ≤ cnt) (hip : ip + 7 ≤ nin)
    (hres : res = streamBits buf (8 * (ip - 1)) 64) :
    BlockLoop buf old nin ip0 cnt0 op0
      (IntTy.u64.wrap (BitOp.apply .u64 .or (B : Int)
        (IntTy.u64.wrap (BitOp.apply .u64 .shl res (IntTy.u8.wrap (IntTy.i64.wrap (BitOp.apply .i64 .and cnt 63)))))))
      (ip + IntTy.i64.wrap (BitOp.apply .i64 .ashr (63 - cnt) 3))
      (IntTy.i64.wrap (BitOp.apply .i64 .or cnt 56)) op hdr buf.length ∧
    ip + IntTy.i64.wrap (BitOp.apply .i64 .ashr (63 - cnt) 3) = ip + (63 - cnt) / 8 ∧
    IntTy.i64.wrap (BitOp.apply .i64 .or cnt 56) = cnt % 8 + 56 := by
  have hw := hinv.window
  have hc64 := hw.high
  rw [← hinv.input] at hw
  obtain ⟨_, _, start, width⟩ := hw
  have W := refill_fast buf nin (B : Int) ip cnt res hn hnl hip hres hc hc64 start width
  rw [hinv.input] at W
  have e1 : ip + IntTy.i64.wrap (BitOp.apply .i64 .ashr (63 - cnt) 3) = ip + (63 - cnt) / 8 := by
    rw [ashr_i64 _ _ (by lia) (by lia) (by lia) (by lia)]; rfl
  have e2 : IntTy.i64.wrap (BitOp.apply .i64 .or cnt 56) = cnt % 8 + 56 := or56_i64 _ hc hc64
  refine ⟨inv_refill hinv W (by rw [e1, e2]; lia) (by rw [e1]; have := hinv.ip_le; lia), e1, e2⟩

theorem run_back {buf old fast : List Int} {nin ip0 cnt0 op0 ip cnt op hdr res ilim olim : Int} {B : Nat}
    (hinv : BlockLoop buf old nin ip0 cnt0 op0 (B : Int) ip cnt op hdr buf.length)
    (hn : 0 ≤ nin) (hnl : nin ≤ buf.length) (hc : 11 ≤ cnt) (hip : ip + 7 ≤ nin)
    (hres : res = streamBits buf (8 * (ip - 1)) 64) (hilim : ilim = nin - 48) (holim : olim = buf.length - 640)
    (hm1 : ¬ilim < ip + IntTy.i64.wrap (BitOp.apply .i64 .ashr (63 - cnt) 3)) (hm2 : ¬olim < op)
    (hop : nin + 1025 ≤ op) :
    RunLoop buf old nin ip0 cnt0 op0
      (IntTy.u64.wrap (BitOp.apply .u64 .or (B : Int)
        (IntTy.u64.wrap (BitOp.apply .u64 .shl res (IntTy.u8.wrap (IntTy.i64.wrap (BitOp.apply .i64 .and cnt 63)))))))
      (ip + IntTy.i64.wrap (BitOp.apply .i64 .ashr (63 - cnt) 3))
      (IntTy.i64.wrap (BitOp.apply .i64 .or cnt 56)) op hdr fast⟦((B % 2048 : Nat) : Int) + 1⟧ ilim olim fast := by
  obtain ⟨R, e1, e2⟩ := run_refill hinv hn hnl (by lia) hip hres
  have hl1 := window_low hinv.window 11 (by lia)
  have hl2 := window_low R.window 11 (by rw [e2]; lia)
  have hpos : 8 * (ip + IntTy.i64.wrap (BitOp.apply .i64 .ashr (63 - cnt) 3) - 1) -
      IntTy.i64.wrap (BitOp.apply .i64 .or cnt 56) = 8 * (ip - 1) - cnt := by rw [e1, e2]; lia
  rw [hpos, ← hl1, Int.toNat_natCast] at hl2
  refine ⟨R, hilim, holim, by rw [e2]; lia, by lia, hop, by lia, ?_⟩
  rw [show (2 : Nat) ^ 11 = 2048 by norm_num] at hl2
  generalize IntTy.u64.wrap (BitOp.apply .u64 .or (B : Int)
    (IntTy.u64.wrap (BitOp.apply .u64 .shl res (IntTy.u8.wrap (IntTy.i64.wrap (BitOp.apply .i64 .and cnt 63)))))) = BB at hl2 ⊢
  have h3 := congrArg (fun n : Nat => (n : Int)) hl2
  simp only [Nat.cast_ofNat, Int.natCast_mod] at h3
  rw [show ((B % 2048 : Nat) : Int) = (B : Int) % 2048 by push_cast; rfl, ← h3]

theorem u32_idx (xs : List Int) (H : ∀ x ∈ xs, IntTy.u32.InRange x) (i : Int) (h1 : 1 ≤ i) (h2 : i ≤ xs.length) :
    0 ≤ xs⟦i⟧ ∧ xs⟦i⟧ < 2 ^ 32 := by
  have h := inRange_idx H h1 h2
  simp only [IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, Bool.false_eq_true, if_false] at h
  constructor <;> lia

theorem u32_ops (e : Int) (h0 : 0 ≤ e) (h : e < 2 ^ 32) :
    IntTy.u32.wrap (BitOp.apply .u32 .lshr e 8) = e / 256 ∧
    IntTy.u32.wrap (BitOp.apply .u32 .lshr e 10) = e / 1024 ∧
    IntTy.u32.wrap (BitOp.apply .u32 .lshr e 16) = e / 65536 ∧
    IntTy.u32.wrap (BitOp.apply .u32 .and e 31) = e % 32 ∧
    IntTy.u32.wrap (BitOp.apply .u32 .and (e / 256) 255) = e / 256 % 256 ∧
    IntTy.u32.wrap (BitOp.apply .u32 .and (e / 256) 3) = e / 256 % 4 ∧
    IntTy.u32.wrap (BitOp.apply .u32 .and (e / 1024) 31) = e / 1024 % 32 ∧
    IntTy.u32.wrap (BitOp.apply .u32 .and (e / 65536) 255) = e / 65536 % 256 := by
  have q8 : 0 ≤ e / 256 ∧ e / 256 < 2 ^ 32 := ⟨Int.ediv_nonneg h0 (by lia), by have := Int.ediv_le_self 256 h0; lia⟩
  have q10 : 0 ≤ e / 1024 ∧ e / 1024 < 2 ^ 32 :=
    ⟨Int.ediv_nonneg h0 (by lia), by have := Int.ediv_le_self 1024 h0; lia⟩
  have q16 : 0 ≤ e / 65536 ∧ e / 65536 < 2 ^ 32 :=
    ⟨Int.ediv_nonneg h0 (by lia), by have := Int.ediv_le_self 65536 h0; lia⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lshr_u32 _ _ h0 h (by lia) (by lia)]; rfl
  · rw [lshr_u32 _ _ h0 h (by lia) (by lia)]; rfl
  · rw [lshr_u32 _ _ h0 h (by lia) (by lia)]; rfl
  · rw [show (31 : Int) = 2 ^ 5 - 1 by norm_num, and_low_u32 _ h0 h 5 (by lia)]; norm_num
  · rw [show (255 : Int) = 2 ^ 8 - 1 by norm_num, and_low_u32 _ q8.1 q8.2 8 (by lia)]; norm_num
  · rw [show (3 : Int) = 2 ^ 2 - 1 by norm_num, and_low_u32 _ q8.1 q8.2 2 (by lia)]; norm_num
  · rw [show (31 : Int) = 2 ^ 5 - 1 by norm_num, and_low_u32 _ q10.1 q10.2 5 (by lia)]; norm_num
  · rw [show (255 : Int) = 2 ^ 8 - 1 by norm_num, and_low_u32 _ q16.1 q16.2 8 (by lia)]; norm_num

theorem shl1_u64n (x : Int) (h0 : 0 ≤ x) (h : x < 63) :
    IntTy.u64.wrap (BitOp.apply .u64 .shl 1 x) = 2 ^ x.toNat := by
  have hp : (2 : Int) ^ x.toNat ≤ 2 ^ 62 := pow_le_pow_right₀ (by lia) (by lia)
  rw [shl_u64 _ _ h0 (by lia), one_mul, Int.emod_eq_of_lt (by positivity) (by lia)]

theorem u64_idx256 (n : Nat) (h : n < 2 ^ 64) :
    IntTy.u64.wrap (BitOp.apply .u64 .and ((n : Nat) : Int) 255) = ((n % 256 : Nat) : Int) := by
  rw [and_u64i _ (by lia) (by exact_mod_cast h) 8 (by lia) 255 (by norm_num)]
  push_cast
  rfl

theorem u64_andn (n : Nat) (h : n < 2 ^ 64) (k : Nat) (hk : k ≤ 64) :
    IntTy.u64.wrap (BitOp.apply .u64 .and ((n : Nat) : Int) (IntTy.u64.wrap (2 ^ k - 1))) =
      ((n % 2 ^ k : Nat) : Int) := by
  rw [u64_mask k hk, and_u64i _ (by lia) (by exact_mod_cast h) k hk _ rfl]
  push_cast
  rfl

structure LenD (LC LS DC DS : List Int) (bb : Nat) (e d : Int) : Prop where
  ent : LenEnt LC LS bb e
  rD_eq : rD LC LS DC DS bb = idec DC DS (bb / 2 ^ (e % 32 + e / 65536 % 32).toNat % 256) 1 8
  dnz : (rD LC LS DC DS bb).2 ≠ 0
  d30 : (rD LC LS DC DS bb).1 < 30
  d0 : 0 ≤ (rD LC LS DC DS bb).1
  m_eq : d % 32 = (rD LC LS DC DS bb).2
  y_eq : d / 1024 % 32 = dextraL (rD LC LS DC DS bb).1
  b_eq : d / 65536 = dbaseL (rD LC LS DC DS bb).1
  m8 : (rD LC LS DC DS bb).2 ≤ 8

theorem len_dist (d0 : List Int) (h : Int) (littab distab litsorted litcount distsorted distcount : List Int)
    (htabs : BlockTabs d0 h littab distab litsorted litcount distsorted distcount) (bb : Nat) (e : Int)
    (hL : LenEnt litcount litsorted bb e) (d : Int)
    (hd : d = distab⟦((bb / 2 ^ (e % 32 + e / 65536 % 32).toNat % 256 : Nat) : Int) + 1⟧)
    (hm : d % 32 ≠ 0) (hv : ¬d / 256 % 4 = 3) : LenD litcount litsorted distcount distsorted bb e d := by
  have hj8 : bb / 2 ^ (e % 32 + e / 65536 % 32).toNat % 256 < 2 ^ 8 := Nat.mod_lt _ (by norm_num)
  have htd := htabs.dist.tab_eq _ hj8
  rw [← hd] at htd
  have hv1 := idec_val distcount distsorted htabs.dist.sorted_sym (bb / 2 ^ (e % 32 + e / 65536 % 32).toNat % 256) 1 8
  have hf1 := tabE1_fields (idec distcount distsorted (bb / 2 ^ (e % 32 + e / 65536 % 32).toNat % 256) 1 8)
    (by rcases hv1 with h | h; left; exact h; right; lia)
  rw [← htd] at hf1
  obtain ⟨_, _, gm, gk, gd⟩ := hf1
  have g1 : (idec distcount distsorted (bb / 2 ^ (e % 32 + e / 65536 % 32).toNat % 256) 1 8).2 ≠ 0 := by rw [← gm]; exact hm
  have hk30 : (idec distcount distsorted (bb / 2 ^ (e % 32 + e / 65536 % 32).toNat % 256) 1 8).1 < 30 := by
    have := gk g1
    split_ifs at this with h <;> first | exact h | exact absurd this hv
  obtain ⟨gy, gb⟩ := gd g1 hk30
  obtain ⟨m, hmeq⟩ : ∃ m : Nat, (idec distcount distsorted (bb / 2 ^ (e % 32 + e / 65536 % 32).toNat % 256) 1 8).2 = m := by
    rcases hv1 with h | h
    · rw [h] at g1; exact absurd rfl g1
    · exact ⟨_, (Int.toNat_of_nonneg (by lia)).symm⟩
  have hm8 : m ≤ 8 := by
    rcases hv1 with h | h
    · rw [h] at g1; exact absurd rfl g1
    · lia
  have hB : B2L litcount litsorted bb / 2 ^ (xL litcount litsorted bb).toNat = bb / 2 ^ (e % 32 + e / 65536 % 32).toNat := by
    rw [show xL litcount litsorted bb = e / 65536 % 32 from hL.x_eq.symm]
    simp only [B2L]
    rw [show (rL litcount litsorted bb).2 = e % 32 from hL.l_eq.symm, Nat.div_div_eq_div_mul, ← pow_add]
    congr 2
    have := hL.l1; have := hL.x_eq
    have hx0 : 0 ≤ e / 65536 % 32 := Int.emod_nonneg _ (by norm_num)
    lia
  have hagree : (bb / 2 ^ (e % 32 + e / 65536 % 32).toNat % 256) % 2 ^ m =
      (bb / 2 ^ (e % 32 + e / 65536 % 32).toNat) % 2 ^ m := by
    rw [show (256 : Nat) = 2 ^ 8 by norm_num, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hm8)]
  have hrD := idec_agree distcount distsorted (bb / 2 ^ (e % 32 + e / 65536 % 32).toNat % 256)
    (bb / 2 ^ (e % 32 + e / 65536 % 32).toNat) 8 m (by rw [hmeq]; lia) (by rw [hmeq]) (by rw [hmeq]; lia) hagree
  have hrD' : rD litcount litsorted distcount distsorted bb =
      idec distcount distsorted (bb / 2 ^ (e % 32 + e / 65536 % 32).toNat % 256) 1 8 := by
    simp only [rD]; rw [hB, hrD]
  have hd0 : 0 ≤ (idec distcount distsorted (bb / 2 ^ (e % 32 + e / 65536 % 32).toNat % 256) 1 8).1 := by
    rcases hv1 with h | h
    · rw [h] at g1; exact absurd rfl g1
    · exact h.1
  exact ⟨hL, hrD', by rw [hrD']; exact g1, by rw [hrD']; exact hk30, by rw [hrD']; exact hd0,
    by rw [hrD', gm], by rw [hrD', gy], by rw [hrD', gb], by rw [hrD', hmeq]; exact_mod_cast hm8⟩

theorem len_entry {buf old : List Int} {nin ip0 cnt0 op0 bb ip cnt op hdr : Int}
    {littab distab litsorted litcount distsorted distcount : List Int}
    (htabs : BlockTabs (old.take nin.toNat) hdr littab distab litsorted litcount distsorted distcount)
    (hinv : BlockLoop buf old nin ip0 cnt0 op0 bb ip cnt op hdr buf.length)
    (hn : 0 ≤ nin) (hnl : nin ≤ old.length) (hp0 : 0 ≤ 8 * (ip0 - 1) - cnt0) (hc : 56 ≤ cnt)
    (hopl : op + 300 ≤ buf.length)
    (e : Int) (hL : LenEnt litcount litsorted bb.toNat e) (d : Int) (hD : LenD litcount litsorted distcount distsorted bb.toNat e d)
    (hchk : ¬(op - nin - 1 < d / 65536 +
      ((bb.toNat / 2 ^ (e % 32 + e / 65536 % 32 + d % 32).toNat % 2 ^ (d / 1024 % 32).toNat : Nat) : Int)))
    (buf2 : List Int) (hb2l : buf2.length = buf.length)
    (hb2 : buf2.take (op - 1 + (e / 1099511627776 +
        ((bb.toNat / 2 ^ (e % 32).toNat % 2 ^ (e / 65536 % 32).toNat : Nat) : Int))).toNat =
      lzc (buf.take (op - 1).toNat)
        (d / 65536 + ((bb.toNat / 2 ^ (e % 32 + e / 65536 % 32 + d % 32).toNat % 2 ^ (d / 1024 % 32).toNat : Nat) : Int))
        (e / 1099511627776 + ((bb.toNat / 2 ^ (e % 32).toNat % 2 ^ (e / 65536 % 32).toNat : Nat) : Int)).toNat) :
    BlockLoop buf2 old nin ip0 cnt0 op0
      ((bb.toNat / 2 ^ (e % 32 + e / 65536 % 32 + d % 32 + d / 1024 % 32).toNat : Nat) : Int) ip
      (cnt - (e % 32 + e / 65536 % 32 + d % 32 + d / 1024 % 32))
      (op + (e / 1099511627776 + ((bb.toNat / 2 ^ (e % 32).toNat % 2 ^ (e / 65536 % 32).toNat : Nat) : Int))) hdr
      buf2.length ∧
      1 ≤ e % 32 + e / 65536 % 32 + d % 32 + d / 1024 % 32 ∧ e % 32 + e / 65536 % 32 + d % 32 + d / 1024 % 32 ≤ 37 ∧
      3 ≤ e / 1099511627776 + ((bb.toNat / 2 ^ (e % 32).toNat % 2 ^ (e / 65536 % 32).toNat : Nat) : Int) ∧
      e / 1099511627776 + ((bb.toNat / 2 ^ (e % 32).toNat % 2 ^ (e / 65536 % 32).toNat : Nat) : Int) ≤ 290 := by
  have hlim := hinv.lim_eq
  have hxb := lextra_bound ((rL litcount litsorted bb.toNat).1 - 257) (by have := hL.s0; lia) (by have := hL.s1; lia)
  have hlb := lbase_bound ((rL litcount litsorted bb.toNat).1 - 257) (by have := hL.s0; lia) (by have := hL.s1; lia)
  have hdb := dbase_bound (rD litcount litsorted distcount distsorted bb.toNat).1 hD.d0 (by have := hD.d30; lia)
  have hdx := dextra_bound (rD litcount litsorted distcount distsorted bb.toNat).1 hD.d0 (by have := hD.d30; lia)
  have hr2 : 1 ≤ (rD litcount litsorted distcount distsorted bb.toNat).2 := by
    have := hD.dnz; have := hD.m8; have hm0 : 0 ≤ (rD litcount litsorted distcount distsorted bb.toNat).2 := by
      rw [← hD.m_eq]; exact Int.emod_nonneg _ (by norm_num)
    lia
  have hl := hL.l_eq; have hx := hL.x_eq; have hbase := hL.base_eq
  have hm := hD.m_eq; have hy := hD.y_eq; have hdbase := hD.b_eq
  have nA : 0 ≤ e % 32 := Int.emod_nonneg _ (by norm_num)
  have nB : 0 ≤ e / 65536 % 32 := Int.emod_nonneg _ (by norm_num)
  have nC : 0 ≤ d % 32 := Int.emod_nonneg _ (by norm_num)
  have nY : 0 ≤ d / 1024 % 32 := Int.emod_nonneg _ (by norm_num)
  have hEb : ((bb.toNat / 2 ^ (e % 32).toNat % 2 ^ (e / 65536 % 32).toNat : Nat) : Int) < 32 := by
    have h1 := Nat.mod_lt (bb.toNat / 2 ^ (e % 32).toNat) (show 0 < 2 ^ (e / 65536 % 32).toNat by positivity)
    have h2 : 2 ^ (e / 65536 % 32).toNat ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by simp only [xL] at hx; lia)
    have h3 : (bb.toNat / 2 ^ (e % 32).toNat % 2 ^ (e / 65536 % 32).toNat : Nat) < 32 := by lia
    exact_mod_cast h3
  have hB2 : B2L litcount litsorted bb.toNat = bb.toNat / 2 ^ (e % 32).toNat := by simp only [B2L]; rw [hl]
  have hlen' : e / 1099511627776 + ((bb.toNat / 2 ^ (e % 32).toNat % 2 ^ (e / 65536 % 32).toNat : Nat) : Int) =
      lbaseL ((rL litcount litsorted bb.toNat).1 - 257) +
        ((B2L litcount litsorted bb.toNat % 2 ^ (lextraL ((rL litcount litsorted bb.toNat).1 - 257)).toNat : Nat) : Int) := by
    rw [hbase, hB2, show lextraL ((rL litcount litsorted bb.toNat).1 - 257) = e / 65536 % 32 from hx.symm]
  have hdist' : d / 65536 +
      ((bb.toNat / 2 ^ (e % 32 + e / 65536 % 32 + d % 32).toNat % 2 ^ (d / 1024 % 32).toNat : Nat) : Int) =
      dbaseL (rD litcount litsorted distcount distsorted bb.toNat).1 +
        ((B2L litcount litsorted bb.toNat / 2 ^ (lextraL ((rL litcount litsorted bb.toNat).1 - 257)).toNat /
          2 ^ (rD litcount litsorted distcount distsorted bb.toNat).2.toNat %
          2 ^ (dextraL (rD litcount litsorted distcount distsorted bb.toNat).1).toNat : Nat) : Int) := by
    rw [hdbase, hB2, show lextraL ((rL litcount litsorted bb.toNat).1 - 257) = e / 65536 % 32 from hx.symm, ← hm, ← hy,
      Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add,
      show (e % 32 + e / 65536 % 32 + d % 32).toNat = (e % 32).toNat + ((e / 65536 % 32).toNat + (d % 32).toNat) by lia]
  rw [hlen', hdist'] at hb2
  rw [hdist'] at hchk
  have M := inv_match htabs hinv hn hnl hp0 hc (rL litcount litsorted bb.toNat) rfl hL.nz hL.s0 hL.s1
    (B2L litcount litsorted bb.toNat) rfl (rD litcount litsorted distcount distsorted bb.toNat) rfl
    ⟨hD.dnz, hD.d30⟩ _ rfl _ rfl (by lia) (by have := hEb; rw [hlen'] at *; lia) hb2l hb2
  have ebb : B2L litcount litsorted bb.toNat / 2 ^ (lextraL ((rL litcount litsorted bb.toNat).1 - 257) +
      (rD litcount litsorted distcount distsorted bb.toNat).2 + dextraL (rD litcount litsorted distcount distsorted bb.toNat).1).toNat =
      bb.toNat / 2 ^ (e % 32 + e / 65536 % 32 + d % 32 + d / 1024 % 32).toNat := by
    rw [hB2, show lextraL ((rL litcount litsorted bb.toNat).1 - 257) = e / 65536 % 32 from hx.symm, ← hm, ← hy,
      Nat.div_div_eq_div_mul, ← pow_add]
    congr 2
    lia
  rw [ebb, ← hlen'] at M
  refine ⟨?_, by have := hL.l1; lia, by have := hL.l11; have := hD.m8; simp only [xL] at hx; lia, by lia, by lia⟩
  rw [show cnt - (e % 32 + e / 65536 % 32 + d % 32 + d / 1024 % 32) = cnt - (rL litcount litsorted bb.toNat).2 -
      (lextraL ((rL litcount litsorted bb.toNat).1 - 257) + (rD litcount litsorted distcount distsorted bb.toNat).2 +
        dextraL (rD litcount litsorted distcount distsorted bb.toNat).1) by
    rw [show lextraL ((rL litcount litsorted bb.toNat).1 - 257) = e / 65536 % 32 from hx.symm, ← hm, ← hy, ← hl]; ring]
  rw [show buf2.length = buf.length from hb2l]
  exact M

theorem lenD_dist {LC LS DC DS : List Int} {bb : Nat} {e d : Int} (hL : LenEnt LC LS bb e)
    (hD : LenD LC LS DC DS bb e d) :
    d / 65536 + ((bb / 2 ^ (e % 32 + e / 65536 % 32 + d % 32).toNat % 2 ^ (d / 1024 % 32).toNat : Nat) : Int) =
      dbaseL (rD LC LS DC DS bb).1 +
        ((B2L LC LS bb / 2 ^ (lextraL ((rL LC LS bb).1 - 257)).toNat /
          2 ^ (rD LC LS DC DS bb).2.toNat % 2 ^ (dextraL (rD LC LS DC DS bb).1).toNat : Nat) : Int) := by
  have hl := hL.l_eq; have hx := hL.x_eq; have hm := hD.m_eq; have hy := hD.y_eq
  have nA : 0 ≤ e % 32 := Int.emod_nonneg _ (by norm_num)
  have nB : 0 ≤ e / 65536 % 32 := Int.emod_nonneg _ (by norm_num)
  have nC : 0 ≤ d % 32 := Int.emod_nonneg _ (by norm_num)
  have hB2 : B2L LC LS bb = bb / 2 ^ (e % 32).toNat := by simp only [B2L]; rw [hl]
  rw [hD.b_eq, hB2, show lextraL ((rL LC LS bb).1 - 257) = e / 65536 % 32 from hx.symm, ← hm, ← hy,
    Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add,
    show (e % 32 + e / 65536 % 32 + d % 32).toNat = (e % 32).toNat + ((e / 65536 % 32).toNat + (d % 32).toNat) by lia]

theorem len_fail {buf old : List Int} {nin ip0 cnt0 op0 bb ip cnt op hdr : Int}
    {littab distab litsorted litcount distsorted distcount : List Int}
    (htabs : BlockTabs (old.take nin.toNat) hdr littab distab litsorted litcount distsorted distcount)
    (hinv : BlockLoop buf old nin ip0 cnt0 op0 bb ip cnt op hdr buf.length)
    (hn : 0 ≤ nin) (hnl : nin ≤ old.length) (hp0 : 0 ≤ 8 * (ip0 - 1) - cnt0) (hc : 56 ≤ cnt)
    (e : Int) (hL : LenEnt litcount litsorted bb.toNat e) (d : Int)
    (hD : LenD litcount litsorted distcount distsorted bb.toNat e d)
    (hchk : op - nin - 1 < d / 65536 +
      ((bb.toNat / 2 ^ (e % 32 + e / 65536 % 32 + d % 32).toNat % 2 ^ (d / 1024 % 32).toNat : Nat) : Int)) :
    Fails (old.take nin.toNat) nin (buf.length - nin) (8 * (ip0 - 1) - cnt0) hdr (outOf old nin op0) := by
  rw [lenD_dist hL hD] at hchk
  exact fail_match htabs hinv hn hnl hp0 hc (rL litcount litsorted bb.toNat) rfl hL.nz hL.s0 hL.s1
    (B2L litcount litsorted bb.toNat) rfl (rD litcount litsorted distcount distsorted bb.toNat) rfl _ rfl _ rfl
    (Or.inr (Or.inl ⟨hD.dnz, hD.d30, hchk⟩))

theorem and63_u8m (c : Int) (h0 : 0 ≤ c) (h : c < 2 ^ 63) :
    IntTy.u8.wrap (IntTy.i64.wrap (BitOp.apply .i64 .and c 63)) = c % 64 := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, c = n := ⟨c.toNat, by lia⟩
  have h63 : n &&& 63 = n % 64 := by
    have h := Nat.and_two_pow_sub_one_eq_mod n 6
    norm_num at h
    exact h
  have hu : unsignedOf .i64 (n : Int) = n := by unfold unsignedOf; simp only [IntTy.bits]; lia
  have hu63 : unsignedOf .i64 (63 : Int) = 63 := by unfold unsignedOf; simp only [IntTy.bits]; lia
  have hb : BitOp.apply .i64 .and (n : Int) 63 = ((n % 64 : Nat) : Int) := by
    show ((unsignedOf .i64 n &&& unsignedOf .i64 63 : Nat) : Int) = _
    rw [hu, hu63, h63]
  have hm : n % 64 < 64 := Nat.mod_lt _ (by norm_num)
  rw [hb, i64_wrap_of _ (by lia) (by lia), u8_wrap_of _ (by lia) (by lia)]
  lia

theorem lent_d (distab : List Int) (hD : ∀ x ∈ distab, IntTy.u32.InRange x) (hDl : (distab.length : Int) = 256)
    (n : Nat) : 0 ≤ distab⟦((n % 256 : Nat) : Int) + 1⟧ ∧ distab⟦((n % 256 : Nat) : Int) + 1⟧ < 2 ^ 32 :=
  u32_idx distab hD _ (by lia) (by have := Nat.mod_lt n (show 0 < 256 by norm_num); lia)

theorem lent_norm1 (e bb : Int) (he0 : 0 ≤ e) (hb0 : 0 ≤ bb) (hb1 : bb < 2 ^ 64) :
    IntTy.u8.wrap (IntTy.i64.wrap (BitOp.apply .i64 .and (e % 32 + e / 65536 % 32) 63)) = e % 32 + e / 65536 % 32 ∧
    IntTy.u8.wrap (IntTy.i64.wrap (BitOp.apply .i64 .and (e % 32) 63)) = e % 32 ∧
    IntTy.u8.wrap (IntTy.i64.wrap (BitOp.apply .i64 .and (e / 65536 % 32) 63)) = e / 65536 % 32 ∧
    IntTy.u64.wrap (BitOp.apply .u64 .lshr bb (e % 32 + e / 65536 % 32)) =
      ((bb.toNat / 2 ^ (e % 32 + e / 65536 % 32).toNat : Nat) : Int) ∧
    IntTy.u64.wrap (BitOp.apply .u64 .lshr bb (e % 32)) = ((bb.toNat / 2 ^ (e % 32).toNat : Nat) : Int) ∧
    IntTy.u64.wrap (BitOp.apply .u64 .shl 1 (e / 65536 % 32)) = 2 ^ (e / 65536 % 32).toNat ∧
    IntTy.u64.wrap (BitOp.apply .u64 .and ((bb.toNat / 2 ^ (e % 32).toNat : Nat) : Int)
        (IntTy.u64.wrap (2 ^ (e / 65536 % 32).toNat - 1))) =
      ((bb.toNat / 2 ^ (e % 32).toNat % 2 ^ (e / 65536 % 32).toNat : Nat) : Int) ∧
    IntTy.u64.wrap (BitOp.apply .u64 .and ((bb.toNat / 2 ^ (e % 32 + e / 65536 % 32).toNat : Nat) : Int) 255) =
      ((bb.toNat / 2 ^ (e % 32 + e / 65536 % 32).toNat % 256 : Nat) : Int) := by
  have hA : 0 ≤ e % 32 ∧ e % 32 < 32 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hB : 0 ≤ e / 65536 % 32 ∧ e / 65536 % 32 < 32 :=
    ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hbn' : (bb.toNat : Int) < 2 ^ 64 := by lia
  have hbn : bb.toNat < 2 ^ 64 := by exact_mod_cast hbn'
  exact ⟨and63_u8 _ (by lia) (by lia), and63_u8 _ hA.1 (by lia), and63_u8 _ hB.1 (by lia),
    lshr_u64 _ _ hb0 hb1 (by lia) (by lia), lshr_u64 _ _ hb0 hb1 hA.1 (by lia),
    shl1_u64n _ hB.1 (by lia),
    u64_andn _ (lt_of_le_of_lt (Nat.div_le_self _ _) hbn) _ (by lia),
    u64_idx256 _ (lt_of_le_of_lt (Nat.div_le_self _ _) hbn)⟩

theorem lent_norm2 (e bb d : Int) (hb0 : 0 ≤ bb) (hb1 : bb < 2 ^ 64) :
    IntTy.u8.wrap (IntTy.i64.wrap (BitOp.apply .i64 .and (e % 32 + e / 65536 % 32 + d % 32) 63)) =
      (e % 32 + e / 65536 % 32 + d % 32) % 64 ∧
    IntTy.u8.wrap (IntTy.i64.wrap (BitOp.apply .i64 .and (d / 1024 % 32) 63)) = d / 1024 % 32 ∧
    IntTy.u8.wrap (IntTy.i64.wrap (BitOp.apply .i64 .and (e % 32 + e / 65536 % 32 + d % 32 + d / 1024 % 32) 63)) =
      (e % 32 + e / 65536 % 32 + d % 32 + d / 1024 % 32) % 64 ∧
    IntTy.u64.wrap (BitOp.apply .u64 .lshr bb ((e % 32 + e / 65536 % 32 + d % 32) % 64)) =
      ((bb.toNat / 2 ^ ((e % 32 + e / 65536 % 32 + d % 32) % 64).toNat : Nat) : Int) ∧
    IntTy.u64.wrap (BitOp.apply .u64 .lshr bb ((e % 32 + e / 65536 % 32 + d % 32 + d / 1024 % 32) % 64)) =
      ((bb.toNat / 2 ^ ((e % 32 + e / 65536 % 32 + d % 32 + d / 1024 % 32) % 64).toNat : Nat) : Int) ∧
    IntTy.u64.wrap (BitOp.apply .u64 .shl 1 (d / 1024 % 32)) = 2 ^ (d / 1024 % 32).toNat ∧
    IntTy.u64.wrap (BitOp.apply .u64 .and
        ((bb.toNat / 2 ^ ((e % 32 + e / 65536 % 32 + d % 32) % 64).toNat : Nat) : Int)
        (IntTy.u64.wrap (2 ^ (d / 1024 % 32).toNat - 1))) =
      ((bb.toNat / 2 ^ ((e % 32 + e / 65536 % 32 + d % 32) % 64).toNat % 2 ^ (d / 1024 % 32).toNat : Nat) : Int) ∧
    IntTy.u64.wrap (BitOp.apply .u64 .and
        ((bb.toNat / 2 ^ ((e % 32 + e / 65536 % 32 + d % 32 + d / 1024 % 32) % 64).toNat : Nat) : Int) 2047) =
      ((bb.toNat / 2 ^ ((e % 32 + e / 65536 % 32 + d % 32 + d / 1024 % 32) % 64).toNat % 2048 : Nat) : Int) := by
  have hA : 0 ≤ e % 32 ∧ e % 32 < 32 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hB : 0 ≤ e / 65536 % 32 ∧ e / 65536 % 32 < 32 :=
    ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hC : 0 ≤ d % 32 ∧ d % 32 < 32 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hY : 0 ≤ d / 1024 % 32 ∧ d / 1024 % 32 < 32 :=
    ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have h3 : 0 ≤ (e % 32 + e / 65536 % 32 + d % 32) % 64 ∧ (e % 32 + e / 65536 % 32 + d % 32) % 64 < 64 :=
    ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have h4 : 0 ≤ (e % 32 + e / 65536 % 32 + d % 32 + d / 1024 % 32) % 64 ∧
      (e % 32 + e / 65536 % 32 + d % 32 + d / 1024 % 32) % 64 < 64 :=
    ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hbn' : (bb.toNat : Int) < 2 ^ 64 := by lia
  have hbn : bb.toNat < 2 ^ 64 := by exact_mod_cast hbn'
  exact ⟨and63_u8m _ (by lia) (by lia), and63_u8 _ hY.1 (by lia), and63_u8m _ (by lia) (by lia),
    lshr_u64 _ _ hb0 hb1 h3.1 h3.2, lshr_u64 _ _ hb0 hb1 h4.1 h4.2, shl1_u64n _ hY.1 (by lia),
    u64_andn _ (lt_of_le_of_lt (Nat.div_le_self _ _) hbn) _ (by lia),
    u64_idx _ (lt_of_le_of_lt (Nat.div_le_self _ _) hbn)⟩

theorem uni_bounds {d0 : List Int} {h : Int} {littab distab litsorted litcount distsorted distcount : List Int}
    (htabs : BlockTabs d0 h littab distab litsorted litcount distsorted distcount) (bb : Nat) (e : Int)
    (he : e = fuseU littab distab ((bb % 2048 : Nat) : Int)) (hu : e / 32768 % 2 = 0) :
    1 ≤ e % 32 ∧ e % 32 ≤ 22 ∧ 0 ≤ e / 33554432 % 512 ∧ e / 33554432 % 512 ≤ 289 ∧
      e / 256 % 64 ≤ e % 32 ∧ 1 ≤ e / 1099511627776 ∧ e / 1099511627776 ≤ 24577 := by
  have hF := fuse_uniform _ _ _ _ _ _ _ _ htabs bb (by rw [← he]; exact hu)
  rw [← he] at hF
  rcases hF with L | D
  · have := L.l1; have := L.l11; have := L.t_eq; have := L.pre_eq; have := L.len_eq; have := L.dist_eq
    lia
  · have := D.l1; have := D.t_eq; have := D.pre_eq; have := D.len_eq; have := D.dist_eq; have := D.t22
    have hxb := lextra_bound ((rL litcount litsorted bb).1 - 257) (by have := D.s0; lia) (by have := D.s1; lia)
    have hdb := dbase_bound (rD litcount litsorted distcount distsorted bb).1 D.d0 (by have := D.d30; lia)
    have hdx := dextra_bound (rD litcount litsorted distcount distsorted bb).1 D.d0 (by have := D.d30; lia)
    have hlb := lbase_bound ((rL litcount litsorted bb).1 - 257) (by have := D.s0; lia) (by have := D.s1; lia)
    have hv' := idec_val distcount distsorted htabs.dist.sorted_sym
      (B2L litcount litsorted bb / 2 ^ (xL litcount litsorted bb).toNat) 1 15
    have hr2 : 0 ≤ (rD litcount litsorted distcount distsorted bb).2 := by
      rcases hv' with h | h
      · have := D.dnz; simp only [rD] at this; rw [h] at this; exact absurd rfl this
      · have := h.2.2.1; lia
    have hEb : 0 ≤ ((B2L litcount litsorted bb % 2 ^ (xL litcount litsorted bb).toNat : Nat) : Int) ∧
        ((B2L litcount litsorted bb % 2 ^ (xL litcount litsorted bb).toNat : Nat) : Int) < 32 := by
      have h1 := Nat.mod_lt (B2L litcount litsorted bb) (show 0 < 2 ^ (xL litcount litsorted bb).toNat by positivity)
      have h2 : 2 ^ (xL litcount litsorted bb).toNat ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by lia)
      constructor
      · positivity
      · have h3 : (B2L litcount litsorted bb % 2 ^ (xL litcount litsorted bb).toNat : Nat) < 32 := by lia
        exact_mod_cast h3
    lia

theorem lent_sizes {LC LS DC DS : List Int} {bb : Nat} {e d : Int} (hL : LenEnt LC LS bb e)
    (hD : LenD LC LS DC DS bb e d) :
    (e % 32 + e / 65536 % 32 + d % 32) % 64 = e % 32 + e / 65536 % 32 + d % 32 ∧
    (e % 32 + e / 65536 % 32 + d % 32 + d / 1024 % 32) % 64 = e % 32 + e / 65536 % 32 + d % 32 + d / 1024 % 32 := by
  have hl11 := hL.l11; have hl1 := hL.l1; have hl := hL.l_eq; have hx := hL.x_eq
  have hxb := lextra_bound ((rL LC LS bb).1 - 257) (by have := hL.s0; lia) (by have := hL.s1; lia)
  have hm8 := hD.m8; have hmq := hD.m_eq; have hyq := hD.y_eq
  have hdx := dextra_bound (rD LC LS DC DS bb).1 hD.d0 (by have := hD.d30; lia)
  simp only [xL] at hx
  have nB : 0 ≤ e / 65536 % 32 := Int.emod_nonneg _ (by norm_num)
  have nC : 0 ≤ d % 32 := Int.emod_nonneg _ (by norm_num)
  have nY : 0 ≤ d / 1024 % 32 := Int.emod_nonneg _ (by norm_num)
  constructor <;> exact Int.emod_eq_of_lt (by lia) (by lia)

theorem lent_vals {LC LS DC DS : List Int} {bb : Nat} {e d : Int} (hL : LenEnt LC LS bb e)
    (hD : LenD LC LS DC DS bb e d) :
    1 ≤ d / 65536 + ((bb / 2 ^ (e % 32 + e / 65536 % 32 + d % 32).toNat % 2 ^ (d / 1024 % 32).toNat : Nat) : Int) ∧
    3 ≤ e / 1099511627776 + ((bb / 2 ^ (e % 32).toNat % 2 ^ (e / 65536 % 32).toNat : Nat) : Int) ∧
    e / 1099511627776 + ((bb / 2 ^ (e % 32).toNat % 2 ^ (e / 65536 % 32).toNat : Nat) : Int) ≤ 290 := by
  have hdb := dbase_bound (rD LC LS DC DS bb).1 hD.d0 (by have := hD.d30; lia)
  have hlb := lbase_bound ((rL LC LS bb).1 - 257) (by have := hL.s0; lia) (by have := hL.s1; lia)
  have hxb := lextra_bound ((rL LC LS bb).1 - 257) (by have := hL.s0; lia) (by have := hL.s1; lia)
  have hb := hD.b_eq; have hbase := hL.base_eq; have hx := hL.x_eq
  simp only [xL] at hx
  have hEb : ((bb / 2 ^ (e % 32).toNat % 2 ^ (e / 65536 % 32).toNat : Nat) : Int) < 32 := by
    have h1 := Nat.mod_lt (bb / 2 ^ (e % 32).toNat) (show 0 < 2 ^ (e / 65536 % 32).toNat by positivity)
    have h2 : 2 ^ (e / 65536 % 32).toNat ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by lia)
    have h3 : (bb / 2 ^ (e % 32).toNat % 2 ^ (e / 65536 % 32).toNat : Nat) < 32 := by lia
    exact_mod_cast h3
  have n1 : (0 : Int) ≤ ((bb / 2 ^ (e % 32 + e / 65536 % 32 + d % 32).toNat % 2 ^ (d / 1024 % 32).toNat : Nat) : Int) :=
    by positivity
  have n2 : (0 : Int) ≤ ((bb / 2 ^ (e % 32).toNat % 2 ^ (e / 65536 % 32).toNat : Nat) : Int) := by positivity
  lia

theorem lent_rng (bb : Nat) (e d : Int) :
    ((bb / 2 ^ (e % 32).toNat % 2 ^ (e / 65536 % 32).toNat : Nat) : Int) < 2 ^ 32 ∧
    ((bb / 2 ^ ((e % 32 + e / 65536 % 32 + d % 32) % 64).toNat % 2 ^ (d / 1024 % 32).toNat : Nat) : Int) < 2 ^ 32 ∧
    ((1 : Int) ≤ 2 ^ (e / 65536 % 32).toNat ∧ (2 : Int) ^ (e / 65536 % 32).toNat ≤ 2 ^ 31) ∧
    ((1 : Int) ≤ 2 ^ (d / 1024 % 32).toNat ∧ (2 : Int) ^ (d / 1024 % 32).toNat ≤ 2 ^ 31) := by
  have hB : e / 65536 % 32 < 32 := Int.emod_lt_of_pos _ (by norm_num)
  have hY : d / 1024 % 32 < 32 := Int.emod_lt_of_pos _ (by norm_num)
  have p1 : 2 ^ (e / 65536 % 32).toNat ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (by lia)
  have p2 : 2 ^ (d / 1024 % 32).toNat ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (by lia)
  have m1 := Nat.mod_lt (bb / 2 ^ (e % 32).toNat) (show 0 < 2 ^ (e / 65536 % 32).toNat by positivity)
  have m2 := Nat.mod_lt (bb / 2 ^ ((e % 32 + e / 65536 % 32 + d % 32) % 64).toNat)
    (show 0 < 2 ^ (d / 1024 % 32).toNat by positivity)
  have q1 : (bb / 2 ^ (e % 32).toNat % 2 ^ (e / 65536 % 32).toNat : Nat) < 2 ^ 32 := by lia
  have q2 : (bb / 2 ^ ((e % 32 + e / 65536 % 32 + d % 32) % 64).toNat % 2 ^ (d / 1024 % 32).toNat : Nat) < 2 ^ 32 := by
    lia
  have p1' : (2 : Int) ^ (e / 65536 % 32).toNat ≤ 2 ^ 31 := by exact_mod_cast p1
  have p2' : (2 : Int) ^ (d / 1024 % 32).toNat ≤ 2 ^ 31 := by exact_mod_cast p2
  exact ⟨by exact_mod_cast q1, by exact_mod_cast q2, ⟨one_le_pow₀ (by norm_num), p1'⟩, ⟨one_le_pow₀ (by norm_num), p2'⟩⟩

end Inflate
