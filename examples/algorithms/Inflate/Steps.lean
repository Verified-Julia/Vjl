import Inflate.Semantics

open Vjl

namespace Inflate

theorem window_nat {d : List Int} {b i c : Int} (win : Window d b i c) :
    ∃ W : Nat, c ≤ W ∧ W ≤ 64 ∧ b.toNat = streamBits d (8 * (i - 1) - c) W := by
  obtain ⟨W, h1, h2, h3⟩ := win.width
  exact ⟨W, h1, h2, by rw [h3, Int.toNat_natCast]⟩

theorem window_shift {d : List Int} {b i c l : Int} (win : Window d b i c) (hl0 : 0 ≤ l) (hl : l ≤ c) :
    Window d ((b.toNat / 2 ^ l.toNat : Nat) : Int) i (c - l) := by
  obtain ⟨W, h1, h2, h3⟩ := window_nat win
  refine ⟨by lia, by have := win.high; lia, win.start, W - l.toNat, by lia, by lia, ?_⟩
  rw [h3, streamBits_div _ _ _ _ (by lia), show 8 * (i - 1) - c + ((l.toNat : Nat) : Int) = 8 * (i - 1) - (c - l) by lia]

theorem rel_pos {d : List Int} {nin p0 h0 p h : Int} {o0 o : List Int} (r : Rel d nin p0 h0 o0 p h o)
    (hp0 : 0 ≤ p0) : 0 ≤ p := le_trans hp0 r.mono

theorem lit_dec {d : List Int} {h b i c : Int} (C S : List Int) (hc : Canon (LLof d h) C S) (win : Window d b i c)
    (hc15 : 15 ≤ c) (hp : 0 ≤ 8 * (i - 1) - c) :
    slit d (8 * (i - 1) - c) h =
      if 8 * (i - 1) - c + (idec C S b.toNat 1 15).2 ≤ 8 * d.length then idec C S b.toNat 1 15 else (-1, 0) := by
  obtain ⟨W, h1, h2, h3⟩ := window_nat win
  rw [h3]
  exact lit_link d _ h C S hc W (by lia) hp

theorem step_lit {d : List Int} {nin p0 h : Int} {o0 o : List Int} (hh : 0 ≤ h) (hd : (d.length : Int) = nin)
    (C S : List Int) (hc : Canon (LLof d h) C S) (hS : ∀ x ∈ S, 0 ≤ x ∧ x < 320) {b i c : Int}
    (win : Window d b i c) (hc15 : 15 ≤ c) (hp0 : 0 ≤ p0) (rel : Rel d nin p0 h o0 (8 * (i - 1) - c) h o)
    (h2 : (idec C S b.toNat 1 15).2 ≠ 0) (h1 : (idec C S b.toNat 1 15).1 < 256) :
    Rel d nin p0 h o0 (8 * (i - 1) - c + (idec C S b.toNat 1 15).2) h (o ++ [(idec C S b.toNat 1 15).1]) := by
  have hp := rel_pos rel hp0
  have ht := lit_dec C S hc win hc15 hp
  have hv := idec_val C S hS b.toNat 1 15
  have hv' : 0 ≤ (idec C S b.toNat 1 15).1 ∧ 1 ≤ (idec C S b.toNat 1 15).2 := by
    rcases hv with hv | hv
    · rw [hv] at h2; exact absurd rfl h2
    · exact ⟨hv.1, hv.2.2.1⟩
  have tr := tr_lit d _ h o hh hp _ _ ht hv'.2 hv'.1 h1
  refine rel_step rel (by lia) (fun _ => ⟨fun h3 => tr.1 (by lia), fun h3 => tr.2 (by lia)⟩)

theorem fail_lit {d : List Int} {nin cap p0 h : Int} {o0 o : List Int} (hh : 0 ≤ h) (hd : (d.length : Int) = nin)
    (C S : List Int) (hc : Canon (LLof d h) C S) (hS : ∀ x ∈ S, 0 ≤ x ∧ x < 320) {b i c : Int}
    (win : Window d b i c) (hc15 : 15 ≤ c) (hp0 : 0 ≤ p0) (rel : Rel d nin p0 h o0 (8 * (i - 1) - c) h o)
    (h2 : (idec C S b.toNat 1 15).2 ≠ 0) (h1 : (idec C S b.toNat 1 15).1 < 256) (hcap : cap ≤ o.length) :
    Fails d nin cap p0 h o0 := by
  have hp := rel_pos rel hp0
  have ht := lit_dec C S hc win hc15 hp
  have hv := idec_val C S hS b.toNat 1 15
  have hv' : 0 ≤ (idec C S b.toNat 1 15).1 ∧ 1 ≤ (idec C S b.toNat 1 15).2 := by
    rcases hv with hv | hv
    · rw [hv] at h2; exact absurd rfl h2
    · exact ⟨hv.1, hv.2.2.1⟩
  have tr := tr_lit d _ h o hh hp _ _ ht hv'.2 hv'.1 h1
  apply fail_from rel
  intro _
  by_cases hf : 8 * (i - 1) - c + (idec C S b.toNat 1 15).2 ≤ 8 * d.length
  · have sm := tr.1 hf
    rw [sm.1]
    by_cases hm : ssize d (8 * (i - 1) - c + (idec C S b.toNat 1 15).2) h
        ((o ++ [(idec C S b.toNat 1 15).1]).length : Int) = -1
    · left; exact hm
    · right
      have := size_ge d _ h _ hm
      simp only [List.length_append, List.length_singleton] at this ⊢
      push_cast at this
      lia
  · left; exact tr.2 (by lia)

theorem step_eob {d : List Int} {nin p0 h : Int} {o0 o : List Int} (hh : 0 ≤ h) (hd : (d.length : Int) = nin)
    (C S : List Int) (hc : Canon (LLof d h) C S) (hS : ∀ x ∈ S, 0 ≤ x ∧ x < 320) {b i c : Int}
    (win : Window d b i c) (hc15 : 15 ≤ c) (hp0 : 0 ≤ p0) (rel : Rel d nin p0 h o0 (8 * (i - 1) - c) h o)
    (h2 : (idec C S b.toNat 1 15).2 ≠ 0) (h1 : (idec C S b.toNat 1 15).1 = 256) :
    Rel d nin p0 h o0 (8 * (i - 1) - c + (idec C S b.toNat 1 15).2) (eobNext d h) o := by
  have hp := rel_pos rel hp0
  have ht := lit_dec C S hc win hc15 hp
  have hv := idec_val C S hS b.toNat 1 15
  have hv' : 1 ≤ (idec C S b.toNat 1 15).2 := by
    rcases hv with hv | hv
    · rw [hv] at h2; exact absurd rfl h2
    · exact hv.2.2.1
  have ht' : slit d (8 * (i - 1) - c) h = if 8 * (i - 1) - c + (idec C S b.toNat 1 15).2 ≤ 8 * d.length then
      (256, (idec C S b.toNat 1 15).2) else (-1, 0) := by
    rw [ht, ← h1]
  have tr := tr_eob d _ h o hh _ ht' hv'
  refine rel_step rel (by lia) (fun _ => ⟨fun h3 => tr.1 (by lia), fun h3 => tr.2 (by lia)⟩)

theorem fail_sym {d : List Int} {nin cap p0 h : Int} {o0 o : List Int} (hh : 0 ≤ h) (hd : (d.length : Int) = nin)
    (C S : List Int) (hc : Canon (LLof d h) C S) {b i c : Int}
    (win : Window d b i c) (hc15 : 15 ≤ c) (hp0 : 0 ≤ p0) (rel : Rel d nin p0 h o0 (8 * (i - 1) - c) h o)
    (hb : (idec C S b.toNat 1 15).2 = 0 ∨ (1 ≤ (idec C S b.toNat 1 15).2 ∧ 285 < (idec C S b.toNat 1 15).1)) :
    Fails d nin cap p0 h o0 := by
  have hp := rel_pos rel hp0
  have ht := lit_dec C S hc win hc15 hp
  apply fail_from rel
  intro _
  left
  exact tr_bad d _ h o.length hh _ _ ht hb

theorem outOf_len (buf : List Int) (nin op : Int) (h0 : 0 ≤ nin) (h1 : nin + 1 ≤ op) (h2 : op ≤ buf.length + 1) :
    ((outOf buf nin op).length : Int) = op - nin - 1 := by
  unfold outOf
  rw [List.length_take, List.length_drop, Nat.min_eq_left (by lia)]
  lia

theorem outOf_idx (buf : List Int) (nin op k : Int) (h0 : 0 ≤ nin) (h3 : 1 ≤ k) (h4 : k ≤ op - nin - 1) :
    (outOf buf nin op)⟦k⟧ = buf⟦nin + k⟧ := by
  unfold outOf
  rw [idx_take _ _ _ h3 (by lia), idx_drop _ _ _ h3, show ((nin.toNat : Nat) : Int) = nin by lia]

theorem outOf_write (buf : List Int) (nin op v : Int) (h0 : 0 ≤ nin) (h1 : nin + 1 ≤ op) (h2 : op ≤ buf.length) :
    outOf (buf⟦op ↦ v⟧) nin (op + 1) = outOf buf nin op ++ [v] := by
  have hl := outOf_len buf nin op h0 h1 (by lia)
  have hl' := outOf_len (buf⟦op ↦ v⟧) nin (op + 1) h0 (by lia) (by rw [length_iset]; lia)
  apply list_ext_idx
  · rw [List.length_append, List.length_singleton]
    lia
  · intro k h3 h4
    have hk : k ≤ op + 1 - nin - 1 := by lia
    rw [outOf_idx _ _ _ _ h0 h3 hk, idx_iset (by lia) (by lia) (by lia)]
    by_cases hko : nin + k = op
    · rw [if_pos hko, idx_append_right _ _ _ (by lia), show k - ((outOf buf nin op).length : Int) = 1 by lia]
      rfl
    · rw [if_neg hko, idx_append_left _ _ _ h3 (by lia), outOf_idx _ _ _ _ h0 h3 (by lia)]

theorem take_split (buf : List Int) (nin op : Int) (h0 : 0 ≤ nin) (h1 : nin + 1 ≤ op) (h2 : op ≤ buf.length + 1) :
    buf.take (op - 1).toNat = buf.take nin.toNat ++ outOf buf nin op := by
  unfold outOf
  rw [show (op - 1).toNat = nin.toNat + (op - nin - 1).toNat by lia, List.take_add]

theorem outOf_copy (buf buf' : List Int) (nin op dist len : Int) (h0 : 0 ≤ nin) (h1 : nin + 1 ≤ op)
    (hl0 : 0 ≤ len) (hl : op + len - 1 ≤ buf.length) (hlen : buf'.length = buf.length) (hd1 : 1 ≤ dist)
    (hd2 : dist ≤ op - nin - 1)
    (hcopy : buf'.take (op - 1 + len).toNat = lzc (buf.take (op - 1).toNat) dist len.toNat) :
    outOf buf' nin (op + len) = lzc (outOf buf nin op) dist len.toNat ∧ buf'.take nin.toNat = buf.take nin.toNat := by
  have ho := outOf_len buf nin op h0 h1 (by lia)
  rw [take_split buf nin op h0 h1 (by lia), lzc_append_left _ _ _ _ hd1 (by lia)] at hcopy
  have htk : ((buf.take nin.toNat).length : Int) = nin := by rw [List.length_take, Nat.min_eq_left (by lia)]; lia
  constructor
  · have e : outOf buf' nin (op + len) = List.drop nin.toNat (List.take (op - 1 + len).toNat buf') := by
      unfold outOf
      rw [List.drop_take]
      congr 1
      lia
    rw [e, hcopy, List.drop_left' (by lia)]
  · have e : buf'.take nin.toNat = (buf'.take (op - 1 + len).toNat).take nin.toNat := by
      rw [List.take_take, Nat.min_eq_left (by lia)]
    rw [e, hcopy, List.take_left' (by lia)]

theorem tabE0_fields (r : Int × Int) (hv : r = (-1, 0) ∨ (0 ≤ r.1 ∧ r.1 < 320 ∧ 1 ≤ r.2 ∧ r.2 ≤ 15)) :
    0 ≤ tabE 0 r ∧ tabE 0 r < 2 ^ 32 ∧ tabE 0 r % 32 = r.2 ∧
      (r.2 ≠ 0 → (tabE 0 r / 256 % 256 = 0 ↔ r.1 < 256)) ∧
      (r.2 ≠ 0 → r.1 < 256 → tabE 0 r / 65536 = r.1) ∧
      (r.2 ≠ 0 → r.1 = 256 → tabE 0 r / 256 % 4 = 2) ∧
      (r.2 ≠ 0 → 286 ≤ r.1 → tabE 0 r / 256 % 4 = 3) ∧
      (r.2 ≠ 0 → 257 ≤ r.1 → r.1 ≤ 285 → tabE 0 r / 256 % 4 = 1 ∧ ldX (tabE 0 r) = lextraL (r.1 - 257) ∧
        tabE 0 r / 65536 = lbaseL (r.1 - 257)) := by
  rcases hv with rfl | ⟨h1, h2, h3, h4⟩
  · simp [tabE]
  · unfold tabE entryOf litE ldX
    rw [if_neg (by lia), if_pos rfl]
    by_cases ha : r.1 < 256
    · rw [if_pos ha]
      refine ⟨by lia, by norm_num; lia, by lia, fun _ => ⟨fun _ => ha, fun _ => by lia⟩, fun _ _ => by lia,
        fun _ h => by lia, fun _ h => by lia, fun _ h => by lia⟩
    · rw [if_neg ha]
      by_cases hb : r.1 = 256
      · rw [if_pos hb]
        refine ⟨by lia, by norm_num; lia, by lia, fun _ => ⟨fun h => by lia, fun h => by lia⟩, fun _ h => by lia,
          fun _ _ => by lia, fun _ h => by lia, fun _ h => by lia⟩
      · rw [if_neg hb]
        by_cases hc : r.1 < 286
        · rw [if_pos hc]
          have := lbase_bound (r.1 - 257) (by lia) (by lia)
          have := lextra_bound (r.1 - 257) (by lia) (by lia)
          refine ⟨by lia, by norm_num; lia, by lia, fun _ => ⟨fun h => by lia, fun h => by lia⟩, fun _ h => by lia,
            fun _ h => by lia, fun _ h => by lia, fun _ _ _ => ⟨by lia, by lia, by lia⟩⟩
        · rw [if_neg hc]
          refine ⟨by lia, by norm_num; lia, by lia, fun _ => ⟨fun h => by lia, fun h => by lia⟩, fun _ h => by lia,
            fun _ h => by lia, fun _ _ => by lia, fun _ _ h => by lia⟩

theorem bits_of_mod (d : List Int) (p : Int) (W : Nat) (x : Int) (hx : x.toNat ≤ W) :
    bits d p x = ((streamBits d p W % 2 ^ x.toNat : Nat) : Int) := by
  rw [bits_eq, streamBits_mod _ _ _ _ hx]

theorem step_match {d : List Int} {nin cap p0 h : Int} {o0 o : List Int} (hh : 0 ≤ h) (hd : (d.length : Int) = nin)
    (LC LS : List Int) (hcL : Canon (LLof d h) LC LS) (hSL : ∀ x ∈ LS, 0 ≤ x ∧ x < 320)
    (DC DS : List Int) (hcD : Canon (DLof d h) DC DS) (hSD : ∀ x ∈ DS, 0 ≤ x ∧ x < 320) {b i c : Int}
    (win : Window d b i c) (hc15 : 15 ≤ c) (hp0 : 0 ≤ p0) (rel : Rel d nin p0 h o0 (8 * (i - 1) - c) h o)
    (r : Int × Int) (hr : r = idec LC LS b.toNat 1 15) (h2 : r.2 ≠ 0) (hs0 : 257 ≤ r.1) (hs : r.1 ≤ 285)
    (hca : r.2 + lextraL (r.1 - 257) + 15 ≤ c)
    (B2 : Nat) (hB2 : B2 = b.toNat / 2 ^ r.2.toNat)
    (r' : Int × Int) (hr' : r' = idec DC DS (B2 / 2 ^ (lextraL (r.1 - 257)).toNat) 1 15)
    (hcd : r'.2 ≠ 0 → r'.1 < 30 → r.2 + lextraL (r.1 - 257) + r'.2 + dextraL r'.1 ≤ c)
    (len : Int) (hlen : len = lbaseL (r.1 - 257) + ((B2 % 2 ^ (lextraL (r.1 - 257)).toNat : Nat) : Int))
    (dist : Int)
    (hdist : dist = dbaseL r'.1 +
      ((B2 / 2 ^ (lextraL (r.1 - 257)).toNat / 2 ^ r'.2.toNat % 2 ^ (dextraL r'.1).toNat : Nat) : Int)) :
    ((r'.2 ≠ 0 ∧ r'.1 < 30) →
        (dist ≤ o.length → Rel d nin p0 h o0 (8 * (i - 1) - c + r.2 + (lextraL (r.1 - 257) + r'.2 + dextraL r'.1)) h
          (lzc o dist len.toNat)) ∧
        ((o.length : Int) < dist → Fails d nin cap p0 h o0) ∧
        (dist ≤ o.length → cap < o.length + len → Fails d nin cap p0 h o0)) ∧
      (¬(r'.2 ≠ 0 ∧ r'.1 < 30) → Fails d nin cap p0 h o0) := by
  have hp := rel_pos rel hp0
  obtain ⟨W, hW1, hW2, hW3⟩ := window_nat win
  have ht := lit_dec LC LS hcL win (by lia) hp
  rw [← hr] at ht
  have hv := idec_val LC LS hSL b.toNat 1 15
  rw [← hr] at hv
  have hl1 : 1 ≤ r.2 ∧ r.2 ≤ 15 := by
    rcases hv with hv | hv
    · rw [hv] at h2; exact absurd rfl h2
    · exact ⟨hv.2.2.1, hv.2.2.2⟩
  have hx := lextra_bound (r.1 - 257) (by lia) (by lia)
  have hB2' : B2 = streamBits d (8 * (i - 1) - c + r.2) (W - r.2.toNat) := by
    rw [hB2, hW3, streamBits_div _ _ _ _ (by lia), show 8 * (i - 1) - c + ((r.2.toNat : Nat) : Int) = 8 * (i - 1) - c + r.2 by lia]
  have tr := tr_len d (8 * (i - 1) - c) h o hh hp r.1 r.2 ht hl1.1 hs0 hs DC DS hcD hSD (W - r.2.toNat) (by lia)
    r' (by rw [hr', hB2'])
  have hlen' : len = lbaseL (r.1 - 257) + bits d (8 * (i - 1) - c + r.2) (lextraL (r.1 - 257)) := by
    rw [hlen, hB2', bits_of_mod _ _ (W - r.2.toNat) _ (by lia)]
  have hv' := idec_val DC DS hSD (B2 / 2 ^ (lextraL (r.1 - 257)).toNat) 1 15
  rw [← hr'] at hv'
  have hlenpos : 0 ≤ len := by
    have := lbase_bound (r.1 - 257) (by lia) (by lia)
    rw [hlen]; lia
  constructor
  · intro ⟨hne, h30⟩
    have hr2 : 0 ≤ r'.1 ∧ 1 ≤ r'.2 ∧ r'.2 ≤ 15 := by
      rcases hv' with hv' | hv'
      · rw [hv'] at hne; exact absurd rfl hne
      · exact ⟨hv'.1, hv'.2.2.1, hv'.2.2.2⟩
    have hxd := dextra_bound r'.1 hr2.1 (by lia)
    have hcd' := hcd hne h30
    have hdist' : dist = dbaseL r'.1 + bits d (8 * (i - 1) - c + r.2 + lextraL (r.1 - 257) + r'.2) (dextraL r'.1) := by
      rw [hdist, hB2', streamBits_div _ _ _ _ (by lia), streamBits_div _ _ _ _ (by lia),
        Int.toNat_of_nonneg hx.1, Int.toNat_of_nonneg (show 0 ≤ r'.2 by lia),
        bits_of_mod _ _ (W - r.2.toNat - (lextraL (r.1 - 257)).toNat - r'.2.toNat) _ (by lia)]
    have trs := tr.1 ⟨hne, h30⟩
    rw [← hdist', ← hlen'] at trs
    refine ⟨fun hdo => ?_, fun hdo => ?_, fun hdo hcap => ?_⟩
    · refine rel_step rel (by lia) (fun _ => ⟨fun h3 => ?_, fun h3 => trs.2 (Or.inl (by lia))⟩)
      rw [show 8 * (i - 1) - c + r.2 + (lextraL (r.1 - 257) + r'.2 + dextraL r'.1) =
        8 * (i - 1) - c + r.2 + lextraL (r.1 - 257) + r'.2 + dextraL r'.1 by ring]
      exact trs.1 (by lia) hdo
    · exact fail_from rel (fun _ => Or.inl (trs.2 (Or.inr hdo)))
    · apply fail_from rel
      intro _
      by_cases hf : 8 * (i - 1) - c + r.2 + lextraL (r.1 - 257) + r'.2 + dextraL r'.1 ≤ 8 * d.length
      · have sm := trs.1 hf hdo
        rw [sm.1]
        by_cases hm : ssize d (8 * (i - 1) - c + r.2 + lextraL (r.1 - 257) + r'.2 + dextraL r'.1) h
            ((lzc o dist len.toNat).length : Int) = -1
        · left; exact hm
        · right
          have := size_ge d _ h _ hm
          rw [lzc_length] at this ⊢
          push_cast at this
          lia
      · left; exact trs.2 (Or.inl (by lia))
  · intro hb
    exact fail_from rel (fun _ => Or.inl (tr.2 hb))

theorem match_room {LC LS DC DS : List Int} (hSL : ∀ x ∈ LS, 0 ≤ x ∧ x < 320) (hSD : ∀ x ∈ DS, 0 ≤ x ∧ x < 320)
    {b B : Nat} {c : Int} (hc : 56 ≤ c) (r : Int × Int) (hr : r = idec LC LS b 1 15) (h2 : r.2 ≠ 0)
    (hs0 : 257 ≤ r.1) (hs : r.1 ≤ 285) (r' : Int × Int) (hr' : r' = idec DC DS B 1 15) :
    r.2 + lextraL (r.1 - 257) + 15 ≤ c ∧
      (r'.2 ≠ 0 → r'.1 < 30 → r.2 + lextraL (r.1 - 257) + r'.2 + dextraL r'.1 ≤ c) := by
  have hv := idec_val LC LS hSL b 1 15
  have hv' := idec_val DC DS hSD B 1 15
  rw [← hr] at hv
  rw [← hr'] at hv'
  have hx := lextra_bound (r.1 - 257) (by lia) (by lia)
  have hr1 : r.2 ≤ 15 := by
    rcases hv with hv | hv
    · rw [hv] at h2; exact absurd rfl h2
    · exact hv.2.2.2
  refine ⟨by lia, fun hne h30 => ?_⟩
  rcases hv' with hv' | hv'
  · rw [hv'] at hne; exact absurd rfl hne
  · have := dextra_bound r'.1 hv'.1 (by lia)
    lia

theorem u32_fields (e : Int) (h0 : 0 ≤ e) (h : e < 2 ^ 32) :
    IntTy.u32.wrap (BitOp.apply .u32 .and e 31) = e % 32 ∧
      IntTy.u32.wrap (BitOp.apply .u32 .and (IntTy.u32.wrap (BitOp.apply .u32 .lshr e 8)) 255) = e / 256 % 256 ∧
      IntTy.u32.wrap (BitOp.apply .u32 .and (IntTy.u32.wrap (BitOp.apply .u32 .lshr e 8)) 3) = e / 256 % 4 ∧
      IntTy.u8.wrap (IntTy.u32.wrap (BitOp.apply .u32 .lshr e 16)) = e / 65536 % 256 := by
  have q8 : 0 ≤ e / 256 ∧ e / 256 < 2 ^ 32 := ⟨Int.ediv_nonneg h0 (by lia), by have := Int.ediv_le_self 256 h0; lia⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (31 : Int) = 2 ^ 5 - 1 by norm_num, and_low_u32 _ h0 h 5 (by lia)]; norm_num
  · rw [lshr_u32 _ _ h0 h (by lia) (by lia), show (2 : Int) ^ (8 : Int).toNat = 256 from rfl,
      show (255 : Int) = 2 ^ 8 - 1 by norm_num, and_low_u32 _ q8.1 q8.2 8 (by lia)]; norm_num
  · rw [lshr_u32 _ _ h0 h (by lia) (by lia), show (2 : Int) ^ (8 : Int).toNat = 256 from rfl,
      show (3 : Int) = 2 ^ 2 - 1 by norm_num, and_low_u32 _ q8.1 q8.2 2 (by lia)]; norm_num
  · rw [lshr_u32 _ _ h0 h (by lia) (by lia), show (2 : Int) ^ (16 : Int).toNat = 65536 from rfl, u8_mod]

theorem lshr_b (b k : Int) (h0 : 0 ≤ b) (h : b < 2 ^ 64) (hk0 : 0 ≤ k) (hk : k < 64) :
    IntTy.u64.wrap (BitOp.apply .u64 .lshr b (IntTy.u8.wrap k)) = ((b.toNat / 2 ^ k.toNat : Nat) : Int) := by
  have := lshr64n b.toNat k (by have : (b.toNat : Int) < 2 ^ 64 := by lia
                                exact_mod_cast this) hk0 hk
  rwa [show ((b.toNat : Nat) : Int) = b by lia] at this

theorem window_range {d : List Int} {b i c : Int} (win : Window d b i c) : 0 ≤ b ∧ b < 2 ^ 64 := by
  obtain ⟨W, h1, h2, h3⟩ := win.width
  have := streamBits_lt_of_le (d := d) (p := 8 * (i - 1) - c) h2
  rw [h3]; constructor <;> push_cast <;> lia

theorem inv_refill {buf old : List Int} {nin ip0 cnt0 op0 bb ip cnt op hdr lim b1 i1 c1 : Int}
    (hinv : BlockLoop buf old nin ip0 cnt0 op0 bb ip cnt op hdr lim)
    (hw1 : Window (old.take nin.toNat) b1 i1 c1) (heq : 8 * (i1 - 1) - c1 = 8 * (ip - 1) - cnt)
    (hi1 : i1 ≤ nin + 64) : BlockLoop buf old nin ip0 cnt0 op0 b1 i1 c1 op hdr lim := by
  obtain ⟨h1, h2, h3, _, _, h6, h7, h8⟩ := hinv
  exact ⟨h1, h2, h3, hw1, hi1, h6, h7, by rw [heq]; exact h8⟩

theorem inv_lit {buf old : List Int} {nin ip0 cnt0 op0 bb ip cnt op hdr lim : Int}
    {littab distab litsorted litcount distsorted distcount : List Int}
    (htabs : BlockTabs (old.take nin.toNat) hdr littab distab litsorted litcount distsorted distcount)
    (hinv : BlockLoop buf old nin ip0 cnt0 op0 bb ip cnt op hdr lim) (hn : 0 ≤ nin) (hnl : nin ≤ old.length)
    (hp0 : 0 ≤ 8 * (ip0 - 1) - cnt0) (hc : 15 ≤ cnt) (hop : op ≤ lim)
    (h2 : (idec litcount litsorted bb.toNat 1 15).2 ≠ 0) (h1 : (idec litcount litsorted bb.toNat 1 15).1 < 256) :
    BlockLoop (buf⟦op ↦ (idec litcount litsorted bb.toNat 1 15).1⟧) old nin ip0 cnt0 op0
      ((bb.toNat / 2 ^ (idec litcount litsorted bb.toNat 1 15).2.toNat : Nat) : Int) ip
      (cnt - (idec litcount litsorted bb.toNat 1 15).2) (op + 1) hdr lim := by
  obtain ⟨hlen, hlim, hin, hwin, hip, hop1, hop2, hrel⟩ := hinv
  have hv := idec_val litcount litsorted htabs.lit.sorted_sym bb.toNat 1 15
  have hr : 1 ≤ (idec litcount litsorted bb.toNat 1 15).2 ∧ (idec litcount litsorted bb.toNat 1 15).2 ≤ 15 := by
    rcases hv with hv | hv
    · rw [hv] at h2; exact absurd rfl h2
    · exact ⟨hv.2.2.1, hv.2.2.2⟩
  have hd : ((old.take nin.toNat).length : Int) = nin := length_take_toNat old nin hn hnl
  have st := step_lit htabs.hh hd litcount litsorted htabs.lit_canon htabs.lit.sorted_sym hwin hc hp0 hrel h2 h1
  refine ⟨by rw [length_iset, hlen], by rw [length_iset]; exact hlim, by rw [take_iset_of_lt _ _ _ _ (by lia), hin],
    window_shift hwin (by lia) (by lia), hip, by lia, by rw [length_iset]; lia, ?_⟩
  rw [outOf_write buf nin op _ hn hop1 (by lia), show 8 * (ip - 1) - (cnt - (idec litcount litsorted bb.toNat 1 15).2) =
    8 * (ip - 1) - cnt + (idec litcount litsorted bb.toNat 1 15).2 by ring]
  exact st

theorem fail_inv_lit {buf old : List Int} {nin ip0 cnt0 op0 bb ip cnt op hdr lim : Int}
    {littab distab litsorted litcount distsorted distcount : List Int}
    (htabs : BlockTabs (old.take nin.toNat) hdr littab distab litsorted litcount distsorted distcount)
    (hinv : BlockLoop buf old nin ip0 cnt0 op0 bb ip cnt op hdr lim) (hn : 0 ≤ nin) (hnl : nin ≤ old.length)
    (hp0 : 0 ≤ 8 * (ip0 - 1) - cnt0) (hc : 15 ≤ cnt) (hop : lim < op)
    (h2 : (idec litcount litsorted bb.toNat 1 15).2 ≠ 0) (h1 : (idec litcount litsorted bb.toNat 1 15).1 < 256) :
    Fails (old.take nin.toNat) nin (buf.length - nin) (8 * (ip0 - 1) - cnt0) hdr (outOf old nin op0) := by
  obtain ⟨hlen, hlim, hin, hwin, hip, hop1, hop2, hrel⟩ := hinv
  have hd : ((old.take nin.toNat).length : Int) = nin := length_take_toNat old nin hn hnl
  have ho := outOf_len buf nin op hn hop1 hop2
  exact fail_lit htabs.hh hd litcount litsorted htabs.lit_canon htabs.lit.sorted_sym hwin hc hp0 hrel h2 h1
    (by lia)

theorem fail_inv_far {buf old : List Int} {nin ip0 cnt0 op0 bb ip cnt op hdr lim : Int}
    (hinv : BlockLoop buf old nin ip0 cnt0 op0 bb ip cnt op hdr lim) (hfar : 8 * nin < 8 * (ip - 1) - cnt) :
    Fails (old.take nin.toNat) nin (buf.length - nin) (8 * (ip0 - 1) - cnt0) hdr (outOf old nin op0) := by
  intro h0
  left
  exact hinv.rel.dead hfar h0

theorem fail_inv_sym {buf old : List Int} {nin ip0 cnt0 op0 bb ip cnt op hdr lim : Int}
    {littab distab litsorted litcount distsorted distcount : List Int}
    (htabs : BlockTabs (old.take nin.toNat) hdr littab distab litsorted litcount distsorted distcount)
    (hinv : BlockLoop buf old nin ip0 cnt0 op0 bb ip cnt op hdr lim) (hn : 0 ≤ nin) (hnl : nin ≤ old.length)
    (hp0 : 0 ≤ 8 * (ip0 - 1) - cnt0) (hc : 15 ≤ cnt)
    (hb : (idec litcount litsorted bb.toNat 1 15).2 = 0 ∨
      (1 ≤ (idec litcount litsorted bb.toNat 1 15).2 ∧ 285 < (idec litcount litsorted bb.toNat 1 15).1)) :
    Fails (old.take nin.toNat) nin (buf.length - nin) (8 * (ip0 - 1) - cnt0) hdr (outOf old nin op0) := by
  obtain ⟨hlen, hlim, hin, hwin, hip, hop1, hop2, hrel⟩ := hinv
  have hd : ((old.take nin.toNat).length : Int) = nin := length_take_toNat old nin hn hnl
  exact fail_sym htabs.hh hd litcount litsorted htabs.lit_canon hwin hc hp0 hrel hb

theorem post_eob {buf old : List Int} {nin ip0 cnt0 op0 bb ip cnt op hdr lim : Int}
    {littab distab litsorted litcount distsorted distcount : List Int}
    (htabs : BlockTabs (old.take nin.toNat) hdr littab distab litsorted litcount distsorted distcount)
    (hinv : BlockLoop buf old nin ip0 cnt0 op0 bb ip cnt op hdr lim) (hn : 0 ≤ nin) (hnl : nin ≤ old.length)
    (hp0 : 0 ≤ 8 * (ip0 - 1) - cnt0) (hc : 15 ≤ cnt)
    (h2 : (idec litcount litsorted bb.toNat 1 15).2 ≠ 0) (h1 : (idec litcount litsorted bb.toNat 1 15).1 = 256) :
    Window (old.take nin.toNat) ((bb.toNat / 2 ^ (idec litcount litsorted bb.toNat 1 15).2.toNat : Nat) : Int) ip
        (cnt - (idec litcount litsorted bb.toNat 1 15).2) ∧
      Rel (old.take nin.toNat) nin (8 * (ip0 - 1) - cnt0) hdr (outOf old nin op0)
        (8 * (ip - 1) - (cnt - (idec litcount litsorted bb.toNat 1 15).2)) (eobNext (old.take nin.toNat) hdr)
        (outOf buf nin op) := by
  obtain ⟨hlen, hlim, hin, hwin, hip, hop1, hop2, hrel⟩ := hinv
  have hv := idec_val litcount litsorted htabs.lit.sorted_sym bb.toNat 1 15
  have hr : 1 ≤ (idec litcount litsorted bb.toNat 1 15).2 ∧ (idec litcount litsorted bb.toNat 1 15).2 ≤ 15 := by
    rcases hv with hv | hv
    · rw [hv] at h2; exact absurd rfl h2
    · exact ⟨hv.2.2.1, hv.2.2.2⟩
  have hd : ((old.take nin.toNat).length : Int) = nin := length_take_toNat old nin hn hnl
  refine ⟨window_shift hwin (by lia) (by lia), ?_⟩
  rw [show 8 * (ip - 1) - (cnt - (idec litcount litsorted bb.toNat 1 15).2) =
    8 * (ip - 1) - cnt + (idec litcount litsorted bb.toNat 1 15).2 by ring]
  exact step_eob htabs.hh hd litcount litsorted htabs.lit_canon htabs.lit.sorted_sym hwin hc hp0 hrel h2 h1

theorem inv_match_gen {buf old buf' : List Int} {nin ip0 cnt0 op0 bb ip cnt op hdr lim : Int}
    {littab distab litsorted litcount distsorted distcount : List Int}
    (htabs : BlockTabs (old.take nin.toNat) hdr littab distab litsorted litcount distsorted distcount)
    (hinv : BlockLoop buf old nin ip0 cnt0 op0 bb ip cnt op hdr lim) (hn : 0 ≤ nin) (hnl : nin ≤ old.length)
    (hp0 : 0 ≤ 8 * (ip0 - 1) - cnt0) (hc : 15 ≤ cnt)
    (r : Int × Int) (hr : r = idec litcount litsorted bb.toNat 1 15) (h2 : r.2 ≠ 0) (hs0 : 257 ≤ r.1) (hs : r.1 ≤ 285)
    (hca : r.2 + lextraL (r.1 - 257) + 15 ≤ cnt)
    (B2 : Nat) (hB2 : B2 = bb.toNat / 2 ^ r.2.toNat)
    (r' : Int × Int) (hr' : r' = idec distcount distsorted (B2 / 2 ^ (lextraL (r.1 - 257)).toNat) 1 15)
    (hok : r'.2 ≠ 0 ∧ r'.1 < 30)
    (hcd : r.2 + lextraL (r.1 - 257) + r'.2 + dextraL r'.1 ≤ cnt)
    (len : Int) (hlen : len = lbaseL (r.1 - 257) + ((B2 % 2 ^ (lextraL (r.1 - 257)).toNat : Nat) : Int))
    (dist : Int)
    (hdist : dist = dbaseL r'.1 +
      ((B2 / 2 ^ (lextraL (r.1 - 257)).toNat / 2 ^ r'.2.toNat % 2 ^ (dextraL r'.1).toNat : Nat) : Int))
    (hd1 : dist ≤ op - nin - 1) (hcap : op + len - 1 ≤ lim)
    (hcl : buf'.length = buf.length)
    (hcopy : buf'.take (op - 1 + len).toNat = lzc (buf.take (op - 1).toNat) dist len.toNat) :
    BlockLoop buf' old nin ip0 cnt0 op0
      ((B2 / 2 ^ (lextraL (r.1 - 257) + r'.2 + dextraL r'.1).toNat : Nat) : Int) ip
      (cnt - r.2 - (lextraL (r.1 - 257) + r'.2 + dextraL r'.1)) (op + len) hdr lim := by
  obtain ⟨hlen0, hlim, hin, hwin, hip, hop1, hop2, hrel⟩ := hinv
  have hd : ((old.take nin.toNat).length : Int) = nin := length_take_toNat old nin hn hnl
  have hv := idec_val litcount litsorted htabs.lit.sorted_sym bb.toNat 1 15
  rw [← hr] at hv
  have hr1 : 1 ≤ r.2 ∧ r.2 ≤ 15 := by
    rcases hv with hv | hv
    · rw [hv] at h2; exact absurd rfl h2
    · exact ⟨hv.2.2.1, hv.2.2.2⟩
  have hv' := idec_val distcount distsorted htabs.dist.sorted_sym (B2 / 2 ^ (lextraL (r.1 - 257)).toNat) 1 15
  rw [← hr'] at hv'
  have hr2 : 0 ≤ r'.1 ∧ 1 ≤ r'.2 ∧ r'.2 ≤ 15 := by
    rcases hv' with hv' | hv'
    · rw [hv'] at hok; exact absurd rfl hok.1
    · exact ⟨hv'.1, hv'.2.2.1, hv'.2.2.2⟩
  have hx := lextra_bound (r.1 - 257) (by lia) (by lia)
  have hxd := dextra_bound r'.1 hr2.1 (by lia)
  have hdb := dbase_bound r'.1 hr2.1 (by lia)
  have hlb := lbase_bound (r.1 - 257) (by lia) (by lia)
  have hlpos : 0 ≤ len := by rw [hlen]; lia
  have hdpos : 1 ≤ dist := by rw [hdist]; lia
  have ho := outOf_len buf nin op hn hop1 hop2
  have sm := step_match htabs.hh hd litcount litsorted htabs.lit_canon htabs.lit.sorted_sym distcount distsorted
    htabs.dist_canon htabs.dist.sorted_sym (cap := buf.length - nin) hwin hc hp0 hrel r hr h2 hs0 hs hca B2 hB2 r' hr'
    (fun _ _ => hcd) len hlen dist hdist
  have rl := (sm.1 hok).1 (by lia)
  have oc := outOf_copy buf buf' nin op dist len hn hop1 hlpos (by lia) hcl hdpos hd1 hcopy
  have w1 := window_shift hwin (show 0 ≤ r.2 by lia) (show r.2 ≤ cnt by lia)
  have w2 := window_shift w1 (show 0 ≤ lextraL (r.1 - 257) + r'.2 + dextraL r'.1 by lia)
    (show lextraL (r.1 - 257) + r'.2 + dextraL r'.1 ≤ cnt - r.2 by lia)
  rw [Int.toNat_natCast, ← hB2] at w2
  refine ⟨by rw [hcl, hlen0], by rw [hcl]; exact hlim, by rw [oc.2, hin], w2, hip, by lia, by rw [hcl]; lia, ?_⟩
  rw [oc.1, show 8 * (ip - 1) - (cnt - r.2 - (lextraL (r.1 - 257) + r'.2 + dextraL r'.1)) =
    8 * (ip - 1) - cnt + r.2 + (lextraL (r.1 - 257) + r'.2 + dextraL r'.1) by ring]
  exact rl


theorem inv_match {buf old buf' : List Int} {nin ip0 cnt0 op0 bb ip cnt op hdr lim : Int}
    {littab distab litsorted litcount distsorted distcount : List Int}
    (htabs : BlockTabs (old.take nin.toNat) hdr littab distab litsorted litcount distsorted distcount)
    (hinv : BlockLoop buf old nin ip0 cnt0 op0 bb ip cnt op hdr lim) (hn : 0 ≤ nin) (hnl : nin ≤ old.length)
    (hp0 : 0 ≤ 8 * (ip0 - 1) - cnt0) (hc : 56 ≤ cnt)
    (r : Int × Int) (hr : r = idec litcount litsorted bb.toNat 1 15) (h2 : r.2 ≠ 0) (hs0 : 257 ≤ r.1) (hs : r.1 ≤ 285)
    (B2 : Nat) (hB2 : B2 = bb.toNat / 2 ^ r.2.toNat)
    (r' : Int × Int) (hr' : r' = idec distcount distsorted (B2 / 2 ^ (lextraL (r.1 - 257)).toNat) 1 15)
    (hok : r'.2 ≠ 0 ∧ r'.1 < 30)
    (len : Int) (hlen : len = lbaseL (r.1 - 257) + ((B2 % 2 ^ (lextraL (r.1 - 257)).toNat : Nat) : Int))
    (dist : Int)
    (hdist : dist = dbaseL r'.1 +
      ((B2 / 2 ^ (lextraL (r.1 - 257)).toNat / 2 ^ r'.2.toNat % 2 ^ (dextraL r'.1).toNat : Nat) : Int))
    (hd1 : dist ≤ op - nin - 1) (hcap : op + len - 1 ≤ lim)
    (hcl : buf'.length = buf.length)
    (hcopy : buf'.take (op - 1 + len).toNat = lzc (buf.take (op - 1).toNat) dist len.toNat) :
    BlockLoop buf' old nin ip0 cnt0 op0
      ((B2 / 2 ^ (lextraL (r.1 - 257) + r'.2 + dextraL r'.1).toNat : Nat) : Int) ip
      (cnt - r.2 - (lextraL (r.1 - 257) + r'.2 + dextraL r'.1)) (op + len) hdr lim := by
  obtain ⟨hca, hcd⟩ := match_room htabs.lit.sorted_sym htabs.dist.sorted_sym hc r hr h2 hs0 hs r' hr'
  exact inv_match_gen htabs hinv hn hnl hp0 (by lia) r hr h2 hs0 hs hca B2 hB2 r' hr' hok (hcd hok.1 hok.2) len hlen
    dist hdist hd1 hcap hcl hcopy

theorem fail_match {buf old : List Int} {nin ip0 cnt0 op0 bb ip cnt op hdr lim : Int}
    {littab distab litsorted litcount distsorted distcount : List Int}
    (htabs : BlockTabs (old.take nin.toNat) hdr littab distab litsorted litcount distsorted distcount)
    (hinv : BlockLoop buf old nin ip0 cnt0 op0 bb ip cnt op hdr lim) (hn : 0 ≤ nin) (hnl : nin ≤ old.length)
    (hp0 : 0 ≤ 8 * (ip0 - 1) - cnt0) (hc : 56 ≤ cnt)
    (r : Int × Int) (hr : r = idec litcount litsorted bb.toNat 1 15) (h2 : r.2 ≠ 0) (hs0 : 257 ≤ r.1) (hs : r.1 ≤ 285)
    (B2 : Nat) (hB2 : B2 = bb.toNat / 2 ^ r.2.toNat)
    (r' : Int × Int) (hr' : r' = idec distcount distsorted (B2 / 2 ^ (lextraL (r.1 - 257)).toNat) 1 15)
    (len : Int) (hlen : len = lbaseL (r.1 - 257) + ((B2 % 2 ^ (lextraL (r.1 - 257)).toNat : Nat) : Int))
    (dist : Int)
    (hdist : dist = dbaseL r'.1 +
      ((B2 / 2 ^ (lextraL (r.1 - 257)).toNat / 2 ^ r'.2.toNat % 2 ^ (dextraL r'.1).toNat : Nat) : Int))
    (hbad : ¬(r'.2 ≠ 0 ∧ r'.1 < 30) ∨ (r'.2 ≠ 0 ∧ r'.1 < 30 ∧ op - nin - 1 < dist) ∨
      (r'.2 ≠ 0 ∧ r'.1 < 30 ∧ dist ≤ op - nin - 1 ∧ lim < op + len - 1)) :
    Fails (old.take nin.toNat) nin (buf.length - nin) (8 * (ip0 - 1) - cnt0) hdr (outOf old nin op0) := by
  obtain ⟨hlen0, hlim, hin, hwin, hip, hop1, hop2, hrel⟩ := hinv
  have hd : ((old.take nin.toNat).length : Int) = nin := length_take_toNat old nin hn hnl
  have ho := outOf_len buf nin op hn hop1 hop2
  obtain ⟨hca, hcd⟩ := match_room htabs.lit.sorted_sym htabs.dist.sorted_sym hc r hr h2 hs0 hs r' hr'
  have sm := step_match htabs.hh hd litcount litsorted htabs.lit_canon htabs.lit.sorted_sym distcount distsorted
    htabs.dist_canon htabs.dist.sorted_sym (cap := buf.length - nin) hwin (by lia) hp0 hrel r hr h2 hs0 hs hca B2 hB2 r'
    hr' hcd len hlen dist hdist
  rcases hbad with hb | ⟨h1, h3, h4⟩ | ⟨h1, h3, h4, h5⟩
  · exact sm.2 hb
  · exact (sm.1 ⟨h1, h3⟩).2.1 (by lia)
  · exact (sm.1 ⟨h1, h3⟩).2.2 (by lia) (by lia)

theorem ld_unfold (DC DS : List Int) (B2 : Nat) (e x base : Int) (hx : ldX e = x) (hb : e / 65536 = base) :
    ldLen (B2 : Int) e = base + ((B2 % 2 ^ x.toNat : Nat) : Int) ∧
      ldR DC DS (B2 : Int) e = idec DC DS (B2 / 2 ^ x.toNat) 1 15 ∧
      ldDist DC DS (B2 : Int) e = dbaseL (idec DC DS (B2 / 2 ^ x.toNat) 1 15).1 +
        ((B2 / 2 ^ x.toNat / 2 ^ (idec DC DS (B2 / 2 ^ x.toNat) 1 15).2.toNat %
          2 ^ (dextraL (idec DC DS (B2 / 2 ^ x.toNat) 1 15).1).toNat : Nat) : Int) ∧
      ldUsed DC DS (B2 : Int) e = x + (idec DC DS (B2 / 2 ^ x.toNat) 1 15).2 +
        dextraL (idec DC DS (B2 / 2 ^ x.toNat) 1 15).1 := by
  unfold ldDist ldUsed ldLen ldR
  simp only [Int.toNat_natCast, hx, hb]
  exact ⟨trivial, trivial, trivial, trivial⟩

end Inflate
