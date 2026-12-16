import Inflate.ClSem

open Vjl

namespace Inflate

theorem idec_short (C S : List Int) (hz : ∀ l : Int, 8 ≤ l → l ≤ 15 → C⟦l + 1⟧ = 0) (b : Nat) (hi : Nat)
    (h7 : 7 ≤ hi) (h15 : hi ≤ 15) : idec C S b 1 hi = idec C S b 1 7 := by
  induction hi with
  | zero => lia
  | succ h ih =>
    by_cases h7' : h + 1 = 7
    · rw [h7']
    · rw [idec_snoc C S b 1 h (by lia) (by lia), ih (by lia) (by lia)]
      split
      · rfl
      next hz2 =>
        have hc0 := hz ((h + 1 : Nat) : Int) (by lia) (by lia)
        have hnh : ¬ HitC C b (h + 1) := by
          unfold HitC
          rw [hc0]
          lia
        rw [if_neg hnh]
        rcases idec_len C S b 1 7 with e | e
        · rw [e]
        · simp only [ne_eq, not_not] at hz2; lia

theorem tabE2_fields (r : Int × Int) (hv : r = (-1, 0) ∨ (0 ≤ r.1 ∧ r.1 < 320 ∧ 1 ≤ r.2 ∧ r.2 ≤ 15)) :
    0 ≤ tabE 2 r ∧ tabE 2 r < 2 ^ 32 ∧ tabE 2 r % 32 = r.2 ∧ (r.2 ≠ 0 → tabE 2 r / 65536 = r.1) := by
  rcases hv with rfl | ⟨h1, h2, h3, h4⟩
  · simp [tabE]
  · unfold tabE entryOf clE
    rw [if_neg (by lia), if_neg (by decide), if_neg (by decide)]
    refine ⟨by lia, by norm_num; lia, by lia, fun _ => by lia⟩

theorem and_mask_nat (b : Int) (h0 : 0 ≤ b) (h : b < 2 ^ 64) (k : Nat) (hk : k ≤ 64) (m : Int) (hm : m = 2 ^ k - 1) :
    IntTy.u64.wrap (BitOp.apply .u64 .and b m) = ((b.toNat % 2 ^ k : Nat) : Int) := by
  rw [hm, and_low_u64 _ h0 h k hk, show b = ((b.toNat : Nat) : Int) by lia]
  push_cast
  rw [Int.toNat_natCast]

theorem cltab_entry {cltab clsorted clcount : List Int} (ht : SymTabs cltab clsorted clcount 2 7)
    (hz : ∀ l : Int, 8 ≤ l → l ≤ 15 → clcount⟦l + 1⟧ = 0) (b : Int) (h0 : 0 ≤ b) (h : b < 2 ^ 64) :
    cltab⟦IntTy.u64.wrap (BitOp.apply .u64 .and b 127) + 1⟧ = tabE 2 (idec clcount clsorted b.toNat 1 15) := by
  rw [and_mask_nat b h0 h 7 (by lia) 127 (by norm_num), ht.tab_eq _ (Nat.mod_lt _ (by positivity)),
    idec_mod _ _ _ _ _ _ le_rfl, idec_short _ _ hz _ 15 (by lia) le_rfl]

theorem rep_unified (d : List Int) (q prev v xw base s : Int) (hq : 0 ≤ q)
    (hx : (xw = 2 ∧ base = 3 ∧ s = 16 ∧ 0 ≤ prev ∧ v = prev) ∨ (xw = 3 ∧ base = 3 ∧ s = 17 ∧ v = 0) ∨
      (xw = 7 ∧ base = 11 ∧ s ≠ 16 ∧ s ≠ 17 ∧ v = 0)) :
    Specs.inflate_cl_repeat d q s prev =
      if 8 * d.length < q + xw then (-1, 0, 0) else (q + xw, v, base + bits d q xw) := by
  rw [rep_eq d q s prev hq]
  rcases hx with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
  · subst h1 h2 h3 h5
    rw [if_pos rfl]
    by_cases hf : 8 * (d.length : Int) < q + 2
    · rw [if_pos (Or.inr hf), if_pos hf]
    · rw [if_neg (by lia), if_neg hf]
  · subst h1 h2 h3 h5
    rw [if_neg (by decide), if_pos rfl]
  · subst h1 h2 h5
    rw [if_neg h3, if_neg h4]

theorem rep16_bad (d : List Int) (q prev : Int) (hq : 0 ≤ q) (hp : prev < 0) :
    Specs.inflate_cl_repeat d q 16 prev = (-1, 0, 0) := by
  rw [rep_eq d q 16 prev hq, if_pos rfl, if_pos (Or.inl hp)]

theorem ll_lit {buf old lens clsorted clcount : List Int} {nin ip0 cnt0 m bb ip cnt i prev b1 i1 c1 : Int}
    (hinv : LensLoop buf old lens nin ip0 cnt0 m clsorted clcount bb ip cnt i prev)
    (hn : 0 ≤ nin) (hnl : nin ≤ buf.length)
    (hw1 : Window (buf.take nin.toNat) b1 i1 c1) (hpos : 8 * (i1 - 1) - c1 = 8 * (ip - 1) - cnt) (hc : 56 ≤ c1)
    (hi9 : i1 ≤ nin + 9) (hS : ∀ x ∈ clsorted, 0 ≤ x ∧ x < 320) (hi : i < m)
    (r : Int × Int) (hr : r = idec clcount clsorted b1.toNat 1 15) (h2 : r.2 ≠ 0) (h16 : r.1 < 16) :
    LensLoop buf old (lens⟦i + 1 ↦ r.1⟧) nin ip0 cnt0 m clsorted clcount ((b1.toNat / 2 ^ r.2.toNat : Nat) : Int) i1
      (c1 - r.2) (i + 1) r.1 := by
  have hv := idec_val clcount clsorted hS b1.toNat 1 15
  rw [← hr] at hv
  have hrb : 0 ≤ r.1 ∧ 1 ≤ r.2 ∧ r.2 ≤ 15 := by
    rcases hv with hv | hv
    · rw [hv] at h2; exact absurd rfl h2
    · exact ⟨hv.1, hv.2.2.1, hv.2.2.2⟩
  obtain ⟨W, hW1, hW2, hW3⟩ := window_nat hw1
  have hd : ((buf.take nin.toNat).length : Int) = nin := length_take_toNat buf nin hn hnl
  have hlen := hinv.len
  have hml := hinv.m_le
  have hc64 := hw1.high
  have hmono := hinv.mono
  have hp0 := hinv.pos0
  refine ⟨by rw [length_iset]; exact hlen, by rw [length_iset]; exact hml, window_shift hw1 (by lia) (by lia), Or.inl hi9,
    hinv.ip0b, by have := hinv.low; lia, by lia, by lia, by lia, hp0, by lia, fun CL hcan => ?_, fun k k0 k1 => ?_⟩
  · obtain ⟨st, vals⟩ := hinv.state CL hcan
    rw [← hpos] at st vals
    have hie := instr_eq (buf.take nin.toNat) (8 * (i1 - 1) - c1) CL clcount clsorted hcan W (by lia) (by lia) prev r
      (by rw [hr, hW3])
    have sst := cl_state_step st hi (show 8 * (i1 - 1) - c1 ≤ 8 * (i1 - 1) - c1 + r.2 by lia) le_rfl (by lia)
      (fun _ h => by rw [hie, if_pos ⟨by rw [hd]; lia, h2⟩, if_pos h16])
      (fun _ h => by rw [hie, if_neg (by rw [hd]; lia)]; simp) (by lia)
    rw [show 8 * (i1 - 1) - (c1 - r.2) = 8 * (i1 - 1) - c1 + r.2 by ring]
    refine ⟨sst.1, fun hp k k0 k1 => ?_⟩
    rw [idx_iset (by lia) (by lia) (by lia)]
    by_cases hk : k = i
    · rw [if_pos (by lia), sst.2 hp k (by lia) (by lia)]
    · rw [if_neg (by lia)]
      exact vals (by lia) k k0 (by lia)
  · rw [idx_iset (by lia) (by lia) (by lia)]
    by_cases hk : k = i
    · rw [if_pos (by lia)]; constructor <;> lia
    · rw [if_neg (by lia)]; exact hinv.small k k0 (by lia)

theorem ll_none {buf old lens clsorted clcount : List Int} {nin ip0 cnt0 m bb ip cnt i prev b1 i1 c1 : Int}
    (hinv : LensLoop buf old lens nin ip0 cnt0 m clsorted clcount bb ip cnt i prev)
    (hn : 0 ≤ nin) (hnl : nin ≤ buf.length)
    (hw1 : Window (buf.take nin.toNat) b1 i1 c1) (hpos : 8 * (i1 - 1) - c1 = 8 * (ip - 1) - cnt) (hc : 56 ≤ c1)
    (hi : i < m) (h0 : (idec clcount clsorted b1.toNat 1 15).2 = 0) :
    ∀ CL, Canon CL clcount clsorted → cle (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0) CL 0 (-1) m = -1 := by
  intro CL hcan
  obtain ⟨W, hW1, hW2, hW3⟩ := window_nat hw1
  have hmono := hinv.mono
  have hp0 := hinv.pos0
  obtain ⟨st, _⟩ := hinv.state CL hcan
  rw [← hpos] at st
  have hie := instr_eq (buf.take nin.toNat) (8 * (i1 - 1) - c1) CL clcount clsorted hcan W (by lia) (by lia) prev _ rfl
  rw [← hW3] at hie
  exact cl_state_fail st hi (fun _ => by rw [hie, if_neg (by tauto)]; simp)

theorem ll_far {buf old lens clsorted clcount : List Int} {nin ip0 cnt0 m bb ip cnt i prev b1 i1 c1 : Int}
    (hinv : LensLoop buf old lens nin ip0 cnt0 m clsorted clcount bb ip cnt i prev)
    (hw1 : Window (buf.take nin.toNat) b1 i1 c1) (hpos : 8 * (i1 - 1) - c1 = 8 * (ip - 1) - cnt) (hfar : nin + 9 < i1) :
    ∀ CL, Canon CL clcount clsorted → cle (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0) CL 0 (-1) m = -1 := by
  intro CL hcan
  have hc64 := hw1.high
  exact (hinv.state CL hcan).1.dead (by lia)

theorem ll_exit {buf old lens clsorted clcount : List Int} {nin ip0 cnt0 m bb ip cnt i prev : Int}
    (hinv : LensLoop buf old lens nin ip0 cnt0 m clsorted clcount bb ip cnt i prev) (hm1 : 1 ≤ m) (hi : ¬i < m) :
    lens.length = old.length ∧ Window (buf.take nin.toNat) bb ip cnt ∧ ip ≤ nin + 9 ∧
      8 * (ip0 - 1) - cnt0 ≤ 8 * (ip - 1) - cnt ∧
      (∀ k, 0 ≤ k → k < m → 0 ≤ lens⟦k + 1⟧ ∧ lens⟦k + 1⟧ ≤ 15) ∧
      ∀ CL, Canon CL clcount clsorted →
        (8 * (ip - 1) - cnt ≤ 8 * nin →
          cle (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0) CL 0 (-1) m = 8 * (ip - 1) - cnt ∧
          ∀ k, 0 ≤ k → k < m → lens⟦k + 1⟧ = clv (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0) CL 0 (-1) m k) ∧
        (8 * nin < 8 * (ip - 1) - cnt → cle (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0) CL 0 (-1) m = -1) := by
  have him : i = m := by have := hinv.high; lia
  subst him
  refine ⟨hinv.len, hinv.window, by rcases hinv.ipb with h | h; exact h; lia, hinv.mono, hinv.small, fun CL hcan => ?_⟩
  obtain ⟨st, vals⟩ := hinv.state CL hcan
  exact ⟨fun hp => ⟨by rw [(st.live hp).1, cle_done _ _ _ _ _ _ le_rfl], vals hp⟩, st.dead⟩

theorem ll_rep {buf old lens clsorted clcount : List Int} {nin ip0 cnt0 m bb ip cnt i prev b1 i1 c1 : Int}
    (hinv : LensLoop buf old lens nin ip0 cnt0 m clsorted clcount bb ip cnt i prev)
    (hn : 0 ≤ nin) (hnl : nin ≤ buf.length)
    (hw1 : Window (buf.take nin.toNat) b1 i1 c1) (hpos : 8 * (i1 - 1) - c1 = 8 * (ip - 1) - cnt) (hc : 56 ≤ c1)
    (hi9 : i1 ≤ nin + 9) (hS : ∀ x ∈ clsorted, 0 ≤ x ∧ x < 320) (hi : i < m)
    (r : Int × Int) (hr : r = idec clcount clsorted b1.toNat 1 15) (h2 : r.2 ≠ 0)
    (xw base v : Int)
    (hx : (xw = 2 ∧ base = 3 ∧ r.1 = 16 ∧ 0 ≤ prev ∧ v = prev) ∨ (xw = 3 ∧ base = 3 ∧ r.1 = 17 ∧ v = 0) ∨
      (xw = 7 ∧ base = 11 ∧ r.1 ≠ 16 ∧ r.1 ≠ 17 ∧ 16 ≤ r.1 ∧ v = 0))
    (rr : Int) (hrr : rr = base + ((b1.toNat / 2 ^ r.2.toNat % 2 ^ xw.toNat : Nat) : Int)) :
    (i + rr ≤ m → RepLoop buf old lens nin ip0 cnt0 m clsorted clcount
      ((b1.toNat / 2 ^ r.2.toNat / 2 ^ xw.toNat : Nat) : Int) i1 (c1 - r.2 - xw) i v rr 0) ∧
    (m < i + rr → ∀ CL, Canon CL clcount clsorted →
      cle (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0) CL 0 (-1) m = -1) := by
  have hv := idec_val clcount clsorted hS b1.toNat 1 15
  rw [← hr] at hv
  have hrb : 0 ≤ r.1 ∧ 1 ≤ r.2 ∧ r.2 ≤ 15 := by
    rcases hv with hv | hv
    · rw [hv] at h2; exact absurd rfl h2
    · exact ⟨hv.1, hv.2.2.1, hv.2.2.2⟩
  have hxb : 2 ≤ xw ∧ xw ≤ 7 ∧ 3 ≤ base ∧ 0 ≤ v ∧ v ≤ 15 := by
    have := hinv.prev_hi; rcases hx with h | h | h <;> lia
  have h16 : 16 ≤ r.1 := by rcases hx with h | h | h <;> lia
  obtain ⟨W, hW1, hW2, hW3⟩ := window_nat hw1
  have hd : ((buf.take nin.toNat).length : Int) = nin := length_take_toNat buf nin hn hnl
  have hc64 := hw1.high
  have hmono := hinv.mono
  have hp0 := hinv.pos0
  set p := 8 * (i1 - 1) - c1 with hpdef
  have hbits : ((b1.toNat / 2 ^ r.2.toNat % 2 ^ xw.toNat : Nat) : Int) = bits (buf.take nin.toNat) (p + r.2) xw := by
    rw [hW3, streamBits_div _ _ _ _ (by lia), bits_of_mod _ _ (W - r.2.toNat) _ (by lia),
      show p + ((r.2.toNat : Nat) : Int) = p + r.2 by lia]
  have hrr0 : base ≤ rr := by rw [hrr]; lia
  have hinstr : ∀ CL, Canon CL clcount clsorted →
      cinstr (buf.take nin.toNat) p CL prev = if p + r.2 + xw ≤ 8 * nin then (p + r.2 + xw, v, rr) else (-1, 0, 0) := by
    intro CL hcan
    have hie := instr_eq (buf.take nin.toNat) p CL clcount clsorted hcan W (by lia) (by lia) prev r (by rw [hr, hW3])
    rw [hie]
    by_cases hf : p + r.2 ≤ 8 * nin
    · rw [if_pos ⟨by rw [hd]; exact hf, h2⟩, if_neg (by lia), rep_unified _ _ prev v xw base r.1 (by lia)
        (by rcases hx with h | h | ⟨h1, h2, h3, h4, _, h6⟩; exact Or.inl h; exact Or.inr (Or.inl h)
            exact Or.inr (Or.inr ⟨h1, h2, h3, h4, h6⟩)), hd, ← hbits, ← hrr]
      by_cases hg : 8 * nin < p + r.2 + xw
      · rw [if_pos hg, if_neg (by lia)]
      · rw [if_neg hg, if_pos (by lia)]
    · rw [if_neg (by rw [hd]; tauto), if_neg (by lia)]
  constructor
  · intro hfit
    refine ⟨hinv.len, hinv.m_le, ?_, hi9, hinv.ip0b, hinv.low, by lia, hfit, le_rfl, by lia, hxb.2.2.2.1, hxb.2.2.2.2,
      hp0, by lia, fun CL hcan => ?_, fun k k0 k1 => hinv.small k k0 (by lia)⟩
    · have w1 := window_shift hw1 (show 0 ≤ r.2 by lia) (show r.2 ≤ c1 by lia)
      have w2 := window_shift w1 (show 0 ≤ xw by lia) (show xw ≤ c1 - r.2 by lia)
      rwa [Int.toNat_natCast] at w2
    · obtain ⟨st, vals⟩ := hinv.state CL hcan
      rw [← hpos] at st vals
      have hi' := hinstr CL hcan
      have sst := cl_state_step st hi (show p ≤ p + r.2 + xw by lia) (by lia) hfit
        (fun _ h => by rw [hi', if_pos h]) (fun _ h => by rw [hi', if_neg (by lia)]; simp) (by lia)
      rw [show 8 * (i1 - 1) - (c1 - r.2 - xw) = p + r.2 + xw by rw [hpdef]; ring]
      exact ⟨sst.1, fun hp k k0 k1 => vals (by lia) k k0 (by lia), fun hp k k0 k1 => sst.2 hp k k0 k1⟩
  · intro hbig CL hcan
    obtain ⟨st, _⟩ := hinv.state CL hcan
    rw [← hpos] at st
    have hi' := hinstr CL hcan
    exact cl_state_fail st hi (fun _ => by
      rw [hi']
      split
      · simp only; lia
      · simp)

theorem ll_rep16_bad {buf old lens clsorted clcount : List Int} {nin ip0 cnt0 m bb ip cnt i prev b1 i1 c1 : Int}
    (hinv : LensLoop buf old lens nin ip0 cnt0 m clsorted clcount bb ip cnt i prev)
    (hn : 0 ≤ nin) (hnl : nin ≤ buf.length)
    (hw1 : Window (buf.take nin.toNat) b1 i1 c1) (hpos : 8 * (i1 - 1) - c1 = 8 * (ip - 1) - cnt) (hc : 56 ≤ c1)
    (hi : i < m) (h2 : (idec clcount clsorted b1.toNat 1 15).2 ≠ 0) (h16 : (idec clcount clsorted b1.toNat 1 15).1 = 16)
    (hprev : prev < 0) :
    ∀ CL, Canon CL clcount clsorted → cle (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0) CL 0 (-1) m = -1 := by
  intro CL hcan
  obtain ⟨W, hW1, hW2, hW3⟩ := window_nat hw1
  have hmono := hinv.mono
  have hp0 := hinv.pos0
  obtain ⟨st, _⟩ := hinv.state CL hcan
  rw [← hpos] at st
  have hie := instr_eq (buf.take nin.toNat) (8 * (i1 - 1) - c1) CL clcount clsorted hcan W (by lia) (by lia) prev _ rfl
  rw [← hW3] at hie
  have h2' : 0 ≤ (idec clcount clsorted b1.toNat 1 15).2 := by
    rcases idec_len clcount clsorted b1.toNat 1 15 with e | e
    · rw [e]
    · lia
  exact cl_state_fail st hi (fun _ => by
    rw [hie]
    split
    · rw [if_neg (by lia), h16, rep16_bad _ _ _ (by lia) hprev]; simp
    · simp)

theorem rep_step {buf old lens clsorted clcount : List Int} {nin ip0 cnt0 m bb ip cnt i v r k : Int}
    (hrep : RepLoop buf old lens nin ip0 cnt0 m clsorted clcount bb ip cnt i v r k) (hk : k < r) :
    RepLoop buf old (lens⟦i + k + 1 ↦ v⟧) nin ip0 cnt0 m clsorted clcount bb ip cnt i v r (k + 1) := by
  obtain ⟨hlen, hml, hw, hipb, hip0b, hlow, hr, hfit, hk0, hkr, hv0, hv1, hp0, hmono, hst, hsmall⟩ := hrep
  refine ⟨by rw [length_iset]; exact hlen, by rw [length_iset]; exact hml, hw, hipb, hip0b, hlow, hr, hfit, by lia, by lia,
    hv0, hv1, hp0, hmono, fun CL hcan => ?_, fun k' k0 k1 => ?_⟩
  · obtain ⟨st, vals, vv⟩ := hst CL hcan
    refine ⟨st, fun hp k' k0 k1 => ?_, vv⟩
    rw [idx_iset (by lia) (by lia) (by lia)]
    by_cases hkk : k' = i + k
    · rw [if_pos (by lia), vv hp k' (by lia) (by lia)]
    · rw [if_neg (by lia)]; exact vals hp k' k0 (by lia)
  · rw [idx_iset (by lia) (by lia) (by lia)]
    by_cases hkk : k' = i + k
    · rw [if_pos (by lia)]; exact ⟨hv0, hv1⟩
    · rw [if_neg (by lia)]; exact hsmall k' k0 (by lia)

theorem rep_exit {buf old lens clsorted clcount : List Int} {nin ip0 cnt0 m bb ip cnt i v r k : Int}
    (hrep : RepLoop buf old lens nin ip0 cnt0 m clsorted clcount bb ip cnt i v r k) (hk : ¬k < r) :
    LensLoop buf old lens nin ip0 cnt0 m clsorted clcount bb ip cnt (i + r) v := by
  obtain ⟨hlen, hml, hw, hipb, hip0b, hlow, hr, hfit, hk0, hkr, hv0, hv1, hp0, hmono, hst, hsmall⟩ := hrep
  have hkk : k = r := by lia
  subst hkk
  exact ⟨hlen, hml, hw, Or.inl hipb, hip0b, by lia, hfit, by lia, hv1, hp0, hmono,
    fun CL hcan => ⟨(hst CL hcan).1, (hst CL hcan).2.1⟩, hsmall⟩

theorem cl_start_state (d : List Int) (nin p0 : Int) (CL C S : List Int) (hcan : Canon CL C S)
    (hd : (d.length : Int) = nin) (hp0 : 0 ≤ p0) (m : Int) (hm : 1 ≤ m) : ClState d nin p0 CL m p0 0 (-1) := by
  refine ⟨fun _ => ⟨rfl, fun _ _ => rfl⟩, fun h => ?_⟩
  have hie := instr_eq d p0 CL C S hcan 15 le_rfl hp0 (-1) _ rfl
  have h2 : 0 ≤ (idec C S (streamBits d p0 15) 1 15).2 := by
    rcases idec_len C S (streamBits d p0 15) 1 15 with e | e
    · rw [e]
    · lia
  exact cle_fail d p0 CL 0 (-1) m (by lia) (by rw [hie, if_neg (by lia)]; simp)

end Inflate
