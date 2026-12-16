import Inflate.DynSteps

open Vjl

namespace Inflate

abbrev cinstr (d : List Int) (p : Int) (CL : List Int) (prev : Int) : Int × Int × Int :=
  Specs.inflate_cl_instr d p CL prev

abbrev cle (d : List Int) (p : Int) (CL : List Int) (i prev m : Int) : Int :=
  Specs.inflate_cl_end d p CL i prev m

abbrev clv (d : List Int) (p : Int) (CL : List Int) (i prev m k : Int) : Int :=
  Specs.inflate_cl_value d p CL i prev m k

theorem cle_done (d : List Int) (p : Int) (CL : List Int) (i prev m : Int) (h : m ≤ i) : cle d p CL i prev m = p := by
  unfold cle
  rw [Specs.inflate_cl_end, if_pos (by lia)]

theorem cle_step (d : List Int) (p : Int) (CL : List Int) (i prev m n v c : Int) (hi : i < m)
    (hs : cinstr d p CL prev = (n, v, c)) (h : 0 ≤ n ∧ 1 ≤ c ∧ i + c ≤ m) :
    cle d p CL i prev m = cle d n CL (i + c) v m ∧
      ∀ k, clv d p CL i prev m k = if k < i + c then v else clv d n CL (i + c) v m k := by
  unfold cinstr at hs
  constructor
  · unfold cle
    rw [Specs.inflate_cl_end, if_neg (by lia), hs]
    simp only [Specs.Named_next_val_count.next_mk, Specs.Named_next_val_count.val_mk,
      Specs.Named_next_val_count.count_mk]
    rw [if_pos (by lia)]
  · intro k
    unfold clv
    rw [Specs.inflate_cl_value, hs]
    simp only [Specs.Named_next_val_count.next_mk, Specs.Named_next_val_count.val_mk,
      Specs.Named_next_val_count.count_mk]
    rw [if_pos (by lia)]

theorem cle_fail (d : List Int) (p : Int) (CL : List Int) (i prev m : Int) (hi : i < m)
    (h : ¬(0 ≤ (cinstr d p CL prev).1 ∧ 1 ≤ (cinstr d p CL prev).2.2 ∧ i + (cinstr d p CL prev).2.2 ≤ m)) :
    cle d p CL i prev m = -1 := by
  unfold cle
  rw [Specs.inflate_cl_end, if_neg (by lia), if_neg (by lia)]

theorem dec_link (d : List Int) (p : Int) (L C S : List Int) (hc : Canon L C S) (w : Nat) (hw : 15 ≤ w) (hp : 0 ≤ p) :
    Specs.huff_decode d p L 1 =
      if p + (idec C S (streamBits d p w) 1 15).2 ≤ 8 * d.length then idec C S (streamBits d p w) 1 15 else (-1, 0) := by
  have := hdecode_eq d p L w hw hp 1 le_rfl
  unfold hdecode at this
  rw [show ((1 : Nat) : Int) = 1 by rfl] at this
  rw [this, idec_eq _ _ _ hc _ _ le_rfl]

theorem instr_eq (d : List Int) (p : Int) (CL C S : List Int) (hc : Canon CL C S) (w : Nat) (hw : 15 ≤ w) (hp : 0 ≤ p)
    (prev : Int) (r : Int × Int) (hr : r = idec C S (streamBits d p w) 1 15) :
    cinstr d p CL prev =
      if p + r.2 ≤ 8 * d.length ∧ r.2 ≠ 0 then
        (if r.1 < 16 then (p + r.2, r.1, 1) else Specs.inflate_cl_repeat d (p + r.2) r.1 prev)
      else (-1, 0, 0) := by
  unfold cinstr
  rw [Specs.inflate_cl_instr, dec_link d p CL C S hc w hw hp, ← hr]
  by_cases h1 : p + r.2 ≤ 8 * d.length
  · rw [show (if p + r.2 ≤ 8 * (d.length : Int) then r else ((-1 : Int), (0 : Int))) = r from if_pos h1]
    by_cases h2 : r.2 = 0 <;> simp [h1, h2, Specs.Named_sym_len.len, Specs.Named_sym_len.sym]
  · rw [show (if p + r.2 ≤ 8 * (d.length : Int) then r else ((-1 : Int), (0 : Int))) = (-1, 0) from if_neg h1]
    simp [h1, Specs.Named_sym_len.len, Specs.Named_sym_len.sym]

theorem rep_eq (d : List Int) (q s prev : Int) (hq : 0 ≤ q) :
    Specs.inflate_cl_repeat d q s prev =
      if s = 16 then (if prev < 0 ∨ 8 * d.length < q + 2 then (-1, 0, 0) else (q + 2, prev, 3 + bits d q 2))
      else if s = 17 then (if 8 * d.length < q + 3 then (-1, 0, 0) else (q + 3, 0, 3 + bits d q 3))
      else (if 8 * d.length < q + 7 then (-1, 0, 0) else (q + 7, 0, 11 + bits d q 7)) := by
  rw [Specs.inflate_cl_repeat]
  simp only [Specs.inflate_fits]
  split
  · split <;> split <;> first | rfl | (exfalso; lia)
  · split
    · split <;> split <;> first | rfl | (exfalso; lia)
    · split <;> split <;> first | rfl | (exfalso; lia)

structure ClState (d : List Int) (nin p0 : Int) (CL : List Int) (m p i prev : Int) : Prop where
  live : p ≤ 8 * nin → cle d p0 CL 0 (-1) m = cle d p CL i prev m ∧
    ∀ k, i ≤ k → clv d p0 CL 0 (-1) m k = clv d p CL i prev m k
  dead : 8 * nin < p → cle d p0 CL 0 (-1) m = -1

theorem cl_state_step {d : List Int} {nin p0 : Int} {CL : List Int} {m p i prev p' v c : Int}
    (st : ClState d nin p0 CL m p i prev) (hi : i < m) (hpp : p ≤ p') (hc : 1 ≤ c) (him : i + c ≤ m)
    (hok : p ≤ 8 * nin → p' ≤ 8 * nin → cinstr d p CL prev = (p', v, c))
    (hbad : p ≤ 8 * nin → 8 * nin < p' → (cinstr d p CL prev).1 < 0) (hp' : 0 ≤ p') :
    ClState d nin p0 CL m p' (i + c) v ∧
      (p' ≤ 8 * nin → ∀ k, i ≤ k → k < i + c → clv d p0 CL 0 (-1) m k = v) := by
  refine ⟨⟨fun h1 => ?_, fun h1 => ?_⟩, fun h1 k k1 k2 => ?_⟩
  · have hp : p ≤ 8 * nin := by lia
    obtain ⟨e1, e2⟩ := st.live hp
    have cs := cle_step d p CL i prev m p' v c hi (hok hp h1) ⟨hp', hc, him⟩
    refine ⟨e1.trans cs.1, fun k hk => ?_⟩
    rw [e2 k (by lia), cs.2 k, if_neg (by lia)]
  · by_cases hp : p ≤ 8 * nin
    · rw [(st.live hp).1]
      exact cle_fail d p CL i prev m hi (by have := hbad hp h1; lia)
    · exact st.dead (by lia)
  · have hp : p ≤ 8 * nin := by lia
    obtain ⟨e1, e2⟩ := st.live hp
    have cs := cle_step d p CL i prev m p' v c hi (hok hp h1) ⟨hp', hc, him⟩
    rw [e2 k k1, cs.2 k, if_pos k2]

theorem cl_state_fail {d : List Int} {nin p0 : Int} {CL : List Int} {m p i prev : Int}
    (st : ClState d nin p0 CL m p i prev) (hi : i < m)
    (hbad : p ≤ 8 * nin →
      ¬(0 ≤ (cinstr d p CL prev).1 ∧ 1 ≤ (cinstr d p CL prev).2.2 ∧ i + (cinstr d p CL prev).2.2 ≤ m)) :
    cle d p0 CL 0 (-1) m = -1 := by
  by_cases hp : p ≤ 8 * nin
  · rw [(st.live hp).1]; exact cle_fail d p CL i prev m hi (hbad hp)
  · exact st.dead (by lia)

structure LensLoop (buf old_lens lens : List Int) (nin ip0 cnt0 m : Int) (clsorted clcount : List Int)
    (bb ip cnt i prev : Int) : Prop where
  len : lens.length = old_lens.length
  m_le : m ≤ lens.length
  window : Window (buf.take nin.toNat) bb ip cnt
  ipb : ip ≤ nin + 9 ∨ (i = 0 ∧ ip = ip0)
  ip0b : ip0 ≤ nin + 300
  low : 0 ≤ i
  high : i ≤ m
  prev_lo : -1 ≤ prev
  prev_hi : prev ≤ 15
  pos0 : 0 ≤ 8 * (ip0 - 1) - cnt0
  mono : 8 * (ip0 - 1) - cnt0 ≤ 8 * (ip - 1) - cnt
  state : ∀ CL, Canon CL clcount clsorted →
    ClState (buf.take nin.toNat) nin (8 * (ip0 - 1) - cnt0) CL m (8 * (ip - 1) - cnt) i prev ∧
    (8 * (ip - 1) - cnt ≤ 8 * nin → ∀ k, 0 ≤ k → k < i →
      lens⟦k + 1⟧ = clv (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0) CL 0 (-1) m k)
  small : ∀ k, 0 ≤ k → k < i → 0 ≤ lens⟦k + 1⟧ ∧ lens⟦k + 1⟧ ≤ 15

structure RepLoop (buf old_lens lens : List Int) (nin ip0 cnt0 m : Int) (clsorted clcount : List Int)
    (bb ip cnt i v r k : Int) : Prop where
  len : lens.length = old_lens.length
  m_le : m ≤ lens.length
  window : Window (buf.take nin.toNat) bb ip cnt
  ipb : ip ≤ nin + 9
  ip0b : ip0 ≤ nin + 300
  low : 0 ≤ i
  r_pos : 1 ≤ r
  fit : i + r ≤ m
  k_lo : 0 ≤ k
  k_hi : k ≤ r
  v_lo : 0 ≤ v
  v_hi : v ≤ 15
  pos0 : 0 ≤ 8 * (ip0 - 1) - cnt0
  mono : 8 * (ip0 - 1) - cnt0 ≤ 8 * (ip - 1) - cnt
  state : ∀ CL, Canon CL clcount clsorted →
    ClState (buf.take nin.toNat) nin (8 * (ip0 - 1) - cnt0) CL m (8 * (ip - 1) - cnt) (i + r) v ∧
    (8 * (ip - 1) - cnt ≤ 8 * nin → ∀ k', 0 ≤ k' → k' < i + k →
      lens⟦k' + 1⟧ = clv (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0) CL 0 (-1) m k') ∧
    (8 * (ip - 1) - cnt ≤ 8 * nin → ∀ k', i ≤ k' → k' < i + r →
      clv (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0) CL 0 (-1) m k' = v)
  small : ∀ k', 0 ≤ k' → k' < i + k → 0 ≤ lens⟦k' + 1⟧ ∧ lens⟦k' + 1⟧ ≤ 15

end Inflate
