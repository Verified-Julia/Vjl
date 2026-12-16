import Inflate.Stored

open Vjl

namespace Inflate

abbrev shdr (d : List Int) (p : Int) : Int × Int × Int × Int × Int := Specs.inflate_header d p

theorem step_hdr (d : List Int) (p n : Int) (hp : 0 ≤ p) (hf : p + 3 ≤ 8 * d.length) : sstep d p (-1) n = shdr d p := by
  unfold sstep shdr
  rw [Specs.inflate_step, if_neg (by decide), if_pos rfl, if_neg]
  simp only [Specs.inflate_fits]
  lia

theorem size_far (d : List Int) (p n : Int) (hf : 8 * d.length < p + 3) : ssize d p (-1) n = -1 := by
  apply size_of_step_err
  unfold sstep
  rw [Specs.inflate_step, if_neg (by decide), if_pos rfl, if_pos]
  simp only [Specs.inflate_fits]
  lia

theorem rel_trans {d : List Int} {nin p0 h0 p h p' h' : Int} {o0 o o' : List Int}
    (r1 : Rel d nin p0 h0 o0 p h o) (r2 : Rel d nin p h o p' h' o') : Rel d nin p0 h0 o0 p' h' o' := by
  refine ⟨le_trans r1.mono r2.mono, fun hp => ?_, fun hp hp0 => ?_⟩
  · exact same_trans (r1.live (le_trans r2.mono hp)) (r2.live hp)
  · by_cases hpp : p ≤ 8 * nin
    · rw [(r1.live hpp).1]; exact r2.dead hp hpp
    · exact r1.dead (by lia) hp0

theorem fail_trans {d : List Int} {nin cap p0 h0 p h : Int} {o0 o : List Int}
    (r1 : Rel d nin p0 h0 o0 p h o) (f : Fails d nin cap p h o) : Fails d nin cap p0 h0 o0 := by
  intro hp0
  by_cases hpp : p ≤ 8 * nin
  · rw [(r1.live hpp).1]; exact f hpp
  · exact Or.inl (r1.dead (by lia) hp0)

theorem fail_dead {d : List Int} {nin cap p0 h0 p h : Int} {o0 o : List Int}
    (r : Rel d nin p0 h0 o0 p h o) (hf : 8 * nin < p) : Fails d nin cap p0 h0 o0 :=
  fun hp0 => Or.inl (r.dead hf hp0)

theorem rel_hdr (d : List Int) (nin p q : Int) (o : List Int) (hd : (d.length : Int) = nin) (hp : 0 ≤ p)
    (hpq : p + 3 ≤ q) (hok : q ≤ 8 * nin → shdr d p = (q, p, 0, 0, 0))
    (hbad : 8 * nin < q → p + 3 ≤ 8 * nin → (shdr d p).2.2.1 < 0) : Rel d nin p (-1) o q p o := by
  refine ⟨by lia, fun hq => ?_, fun hq hp8 => ?_⟩
  · have e : sstep d p (-1) o.length = (q, p, 0, 0, 0) := by rw [step_hdr _ _ _ hp (by lia), hok hq]
    refine same_step d p (-1) o _ e (by simp) (by simp) (by simp only; lia) (by simp only; lia) o ?_ ?_
    · simp [Specs.inflate_emit]
    · simp [Specs.inflate_emitted]
  · by_cases h3 : p + 3 ≤ 8 * nin
    · apply size_err
      unfold skind
      rw [step_hdr _ _ _ hp (by lia)]
      exact hbad hq h3
    · exact size_far d p _ (by lia)

theorem fail_hdr (d : List Int) (nin cap p : Int) (o : List Int) (hd : (d.length : Int) = nin) (hp : 0 ≤ p)
    (hbad : p + 3 ≤ 8 * nin → (shdr d p).2.2.1 < 0) : Fails d nin cap p (-1) o := by
  intro hp8
  left
  by_cases h3 : p + 3 ≤ 8 * nin
  · apply size_err
    unfold skind
    rw [step_hdr _ _ _ hp (by lia)]
    exact hbad h3
  · exact size_far d p _ (by lia)

theorem hdr_kind (d : List Int) (p : Int) :
    shdr d p = if bits d (p + 1) 2 = 0 then sstored d p (salign (p + 3))
      else if bits d (p + 1) 2 = 1 then (p + 3, p, 0, 0, 0)
      else if bits d (p + 1) 2 = 2 ∧ Specs.inflate_dyn_ok d p then (sdynend d p, p, 0, 0, 0)
      else (p, -1, -1, 0, 0) := by
  unfold shdr
  rw [Specs.inflate_header]
  rfl

theorem rel_stored (d : List Int) (nin p : Int) (o : List Int) (hd : (d.length : Int) = nin) (hp : 0 ≤ p)
    (hk : bits d (p + 1) 2 = 0) (hs3 : (sstored d p (salign (p + 3))).2.2.1 = 3)
    (hs1 : (sstored d p (salign (p + 3))).1 ≤ 8 * nin)
    (hsp : p + 3 + 32 ≤ (sstored d p (salign (p + 3))).1) (hL0 : 0 ≤ (sstored d p (salign (p + 3))).2.2.2.1) :
    Rel d nin p (-1) o (sstored d p (salign (p + 3))).1 (sstored d p (salign (p + 3))).2.1
      (o ++ storedOut d (sstored d p (salign (p + 3))).2.2.2.2 (sstored d p (salign (p + 3))).2.2.2.1) := by
  set S := sstored d p (salign (p + 3)) with hS
  have e : sstep d p (-1) o.length = S := by rw [step_hdr _ _ _ hp (by lia), hdr_kind, if_pos hk]
  refine ⟨by lia, fun _ => ?_, fun h _ => absurd h (by lia)⟩
  refine same_step d p (-1) o S e (by lia) (by lia) (by lia) (by lia) _ ?_ ?_
  · rw [hs3]
    simp only [Specs.inflate_emit]
    rw [if_neg (by decide), if_neg (by decide), if_pos trivial]
    rfl
  · rw [hs3]
    simp only [Specs.inflate_emitted, List.length_append]
    rw [if_neg (by decide), if_pos (Or.inr trivial)]
    unfold storedOut
    simp only [List.length_map, irange, List.length_range]
    push_cast
    lia

theorem size_final (d : List Int) (p n : Int) : ssize d p (-2) n = n := by
  unfold ssize
  rw [Specs.inflate_size, if_pos]
  simp [Specs.inflate_step]

theorem out_final (d : List Int) (p : Int) (o : List Int) : sout d p (-2) o = o := by
  unfold sout
  rw [Specs.inflate_out, if_neg]
  simp [Specs.inflate_step]

structure Arrs6 (littab distab litsorted litcount distsorted distcount : List Int) : Prop where
  littab_len : (littab.length : Int) = 2048
  distab_len : (distab.length : Int) = 256
  litsorted_len : (litsorted.length : Int) = 288
  litcount_len : (litcount.length : Int) = 16
  distsorted_len : (distsorted.length : Int) = 32
  distcount_len : (distcount.length : Int) = 16
  litsorted_sym : ∀ x ∈ litsorted, 0 ≤ x ∧ x < 320
  distsorted_sym : ∀ x ∈ distsorted, 0 ≤ x ∧ x < 320

structure MainLoop (buf old : List Int) (nin bb ip cnt op : Int) (final : Bool)
    (littab distab litsorted litcount distsorted distcount : List Int) : Prop where
  len : buf.length = old.length
  input : buf.take nin.toNat = old.take nin.toNat
  nin0 : 0 ≤ nin
  ninl : nin ≤ old.length
  bl : (old.length : Int) < 2 ^ 56
  window : Window (old.take nin.toNat) bb ip cnt
  ipb : ip ≤ nin + 8
  pos : 0 ≤ 8 * (ip - 1) - cnt
  opl : nin + 1 ≤ op
  oph : op ≤ buf.length + 1
  rel : Rel (old.take nin.toNat) nin 0 (-1) [] (8 * (ip - 1) - cnt) (if final then -2 else -1) (outOf buf nin op)
  arrs : Arrs6 littab distab litsorted litcount distsorted distcount

theorem slice_take (l : List Int) (nin : Int) (h0 : 0 ≤ nin) : Vjl.slice l 1 nin = l.take nin.toNat := by
  unfold Vjl.slice
  rw [show ((1 : Int) - 1).toNat = 0 by rfl, List.drop_zero, show nin - 1 + 1 = nin by ring]

theorem ens_fail (old buf : List Int) (nin : Int) (h0 : 0 ≤ nin) (hn : nin ≤ old.length)
    (hlen : buf.length = old.length)
    (f : Fails (old.take nin.toNat) nin (buf.length - nin) 0 (-1) []) : inflate!.ensures old buf nin (-1) := by
  have hf := f (by lia)
  simp only [List.length_nil, Nat.cast_zero] at hf
  have hX : nin < 1 ∨ (1 ≤ (1 : Int) ∧ nin ≤ (old.length : Int)) := Or.inr ⟨le_rfl, hn⟩
  unfold inflate!.ensures Vjl.Contract.present
  rw [slice_take old nin h0]
  have hv : Specs.inflate_valid_size (old.take nin.toNat) = ssize (old.take nin.toNat) 0 (-1) 0 := rfl
  rw [hv]
  refine ⟨⟨⟨hX, fun _ => hX⟩, ?_⟩, Or.inl (by decide)⟩
  rw [if_neg]
  rcases hf with h | h
  · rw [h]; intro hh; lia
  · intro hh; rw [hlen] at h; lia

theorem ens_ok (old buf : List Int) (nin p op : Int) (h0 : 0 ≤ nin) (hn : nin ≤ old.length)
    (hlen : buf.length = old.length) (hop1 : nin + 1 ≤ op) (hop2 : op ≤ buf.length + 1) (hp : p ≤ 8 * nin)
    (r : Rel (old.take nin.toNat) nin 0 (-1) [] p (-2) (outOf buf nin op)) :
    inflate!.ensures old buf nin (op - nin - 1) := by
  have sm := r.live hp
  have ho := outOf_len buf nin op h0 hop1 hop2
  have hsz : ssize (old.take nin.toNat) 0 (-1) 0 = op - nin - 1 := by
    have := sm.1
    simp only [List.length_nil, Nat.cast_zero] at this
    rw [this, size_final, ho]
  have hout : sout (old.take nin.toNat) 0 (-1) [] = outOf buf nin op := by rw [sm.2, out_final]
  have hX : nin < 1 ∨ (1 ≤ (1 : Int) ∧ nin ≤ (old.length : Int)) := Or.inr ⟨le_rfl, hn⟩
  unfold inflate!.ensures Vjl.Contract.present
  rw [slice_take old nin h0]
  have hv : Specs.inflate_valid_size (old.take nin.toNat) = ssize (old.take nin.toNat) 0 (-1) 0 := rfl
  have hres : Specs.inflate_result (old.take nin.toNat) = sout (old.take nin.toNat) 0 (-1) [] := rfl
  rw [hv, hres, hsz, hout]
  refine ⟨⟨⟨hX, fun _ => hX⟩, ?_⟩, Or.inr ⟨⟨hX, ho⟩, fun k hk => ?_⟩⟩
  · rw [if_pos ⟨⟨hX, by lia⟩, ⟨hX, by lia⟩⟩]
  · rw [mem_irange] at hk
    refine ⟨⟨by lia, by lia⟩, hX, ?_⟩
    rw [outOf_idx buf nin op k h0 hk.1 (by lia)]

theorem bits_one (d : List Int) (p : Int) : bits d p 1 = bit d p := rfl

theorem stored_succ (d : List Int) (p : Int) (hp : 0 ≤ p)
    (h3 : (sstored d p (salign (p + 3))).2.2.1 = 3) :
    (sstored d p (salign (p + 3))).1 ≤ 8 * d.length ∧ p + 35 ≤ (sstored d p (salign (p + 3))).1 ∧
      0 ≤ (sstored d p (salign (p + 3))).2.2.2.1 ∧
      (sstored d p (salign (p + 3))).2.1 = (if bit d p = 1 then -2 else -1) := by
  rw [align_eq] at h3 ⊢
  rw [stored_val _ _ _ (by lia)] at h3 ⊢
  split at h3
  next hc =>
    have := bits_nonneg d (8 * ((p + 3 + 7) / 8)) 16
    rw [if_pos hc]
    refine ⟨by lia, by lia, by lia, rfl⟩
  · simp at h3

theorem hdr_fixed (d : List Int) (p : Int) (hk : bits d (p + 1) 2 = 1) : shdr d p = (p + 3, p, 0, 0, 0) := by
  rw [hdr_kind, if_neg (by lia), if_pos hk]

theorem hdr_dyn (d : List Int) (p : Int) (hk : bits d (p + 1) 2 = 2) (hok : Specs.inflate_dyn_ok d p) :
    shdr d p = (sdynend d p, p, 0, 0, 0) := by
  rw [hdr_kind, if_neg (by lia), if_neg (by lia), if_pos ⟨hk, hok⟩]

theorem hdr_bad (d : List Int) (p : Int)
    (hb : bits d (p + 1) 2 = 3 ∨ (bits d (p + 1) 2 = 2 ∧ ¬Specs.inflate_dyn_ok d p)) :
    (shdr d p).2.2.1 < 0 := by
  rw [hdr_kind]
  rcases hb with h | ⟨h, h2⟩
  · rw [if_neg (by lia), if_neg (by lia), if_neg (by intro hh; lia)]; simp
  · rw [if_neg (by lia), if_neg (by lia), if_neg (by intro hh; exact h2 hh.2)]; simp

theorem it_stored_ok {d : List Int} {nin p : Int} {o : List Int} (hd : (d.length : Int) = nin)
    (r : Rel d nin 0 (-1) [] p (-1) o) (hp : 0 ≤ p) (hk : bits d (p + 1) 2 = 0)
    (h3 : (sstored d p (salign (p + 3))).2.2.1 = 3) :
    Rel d nin 0 (-1) [] (sstored d p (salign (p + 3))).1 (if bit d p = 1 then -2 else -1)
      (o ++ storedOut d (sstored d p (salign (p + 3))).2.2.2.2 (sstored d p (salign (p + 3))).2.2.2.1) := by
  obtain ⟨a1, a2, a3, a4⟩ := stored_succ d p hp h3
  have rs := rel_stored d nin p o hd hp hk h3 (by lia) (by lia) a3
  rw [a4] at rs
  exact rel_trans r rs

theorem it_stored_fail {d : List Int} {nin cap p : Int} {o : List Int} (hd : (d.length : Int) = nin)
    (r : Rel d nin 0 (-1) [] p (-1) o) (hp : 0 ≤ p) (hk : bits d (p + 1) 2 = 0)
    (hS : p + 3 ≤ 8 * nin → (sstored d p (salign (p + 3))).2.2.1 = -1 ∨
      ((sstored d p (salign (p + 3))).2.2.1 = 3 ∧ cap < o.length + (sstored d p (salign (p + 3))).2.2.2.1)) :
    Fails d nin cap 0 (-1) [] := by
  apply fail_trans r
  intro hp8
  by_cases h3 : p + 3 ≤ 8 * nin
  · rcases hS h3 with he | ⟨h33, hcap⟩
    · left
      apply size_err
      unfold skind
      rw [step_hdr _ _ _ hp (by lia), hdr_kind, if_pos hk, he]
      decide
    · obtain ⟨a1, a2, a3, a4⟩ := stored_succ d p hp h33
      have rs := rel_stored d nin p o hd hp hk h33 (by lia) (by lia) a3
      have sm := rs.live (by lia)
      rw [sm.1]
      have hl : ((storedOut d (sstored d p (salign (p + 3))).2.2.2.2 (sstored d p (salign (p + 3))).2.2.2.1).length : Int) =
          (sstored d p (salign (p + 3))).2.2.2.1 := by
        unfold storedOut; simp only [List.length_map, irange, List.length_range]; lia
      clear rs sm hS
      generalize sstored d p (salign (p + 3)) = S at *
      generalize hO : o ++ storedOut d S.2.2.2.2 S.2.2.2.1 = O at *
      have hOl : (O.length : Int) = o.length + S.2.2.2.1 := by rw [← hO, List.length_append]; push_cast; lia
      by_cases hm : ssize d S.1 S.2.1 (O.length : Int) = -1
      · left; exact hm
      · right
        have := size_ge d _ _ _ hm
        lia
  · left; exact size_far d p _ (by lia)

theorem it_hdr_fail {d : List Int} {nin cap p : Int} {o : List Int} (hd : (d.length : Int) = nin)
    (r : Rel d nin 0 (-1) [] p (-1) o) (hp : 0 ≤ p) (hbad : (shdr d p).2.2.1 < 0) : Fails d nin cap 0 (-1) [] :=
  fail_trans r (fail_hdr d nin cap p o hd hp (fun _ => hbad))

theorem it_block_ok {d : List Int} {nin p q p' h' : Int} {o o' : List Int} (hd : (d.length : Int) = nin)
    (r : Rel d nin 0 (-1) [] p (-1) o) (hp : 0 ≤ p) (hpq : p + 3 ≤ q)
    (hok : q ≤ 8 * nin → shdr d p = (q, p, 0, 0, 0)) (hbad : 8 * nin < q → p + 3 ≤ 8 * nin → (shdr d p).2.2.1 < 0)
    (rb : Rel d nin q p o p' h' o') : Rel d nin 0 (-1) [] p' h' o' :=
  rel_trans r (rel_trans (rel_hdr d nin p q o hd hp hpq hok hbad) rb)

theorem it_block_fail {d : List Int} {nin cap p q : Int} {o : List Int} (hd : (d.length : Int) = nin)
    (r : Rel d nin 0 (-1) [] p (-1) o) (hp : 0 ≤ p) (hpq : p + 3 ≤ q)
    (hok : q ≤ 8 * nin → shdr d p = (q, p, 0, 0, 0)) (hbad : 8 * nin < q → p + 3 ≤ 8 * nin → (shdr d p).2.2.1 < 0)
    (fb : Fails d nin cap q p o) : Fails d nin cap 0 (-1) [] :=
  fail_trans r (fail_trans (rel_hdr d nin p q o hd hp hpq hok hbad) fb)

theorem hdr_tab (d : List Int) (nin p q kind : Int) (hk : kind = bits d (p + 1) 2) (hkind : kind = 1 ∨ kind = 2)
    (h1 : kind = 1 → q = p + 3)
    (h2 : kind = 2 → Specs.inflate_dyn_ok d p ∧ sdynend d p = q ∧ q ≤ 8 * nin ∧ p + 3 ≤ q) :
    p + 3 ≤ q ∧ (q ≤ 8 * nin → shdr d p = (q, p, 0, 0, 0)) ∧ (8 * nin < q → p + 3 ≤ 8 * nin → (shdr d p).2.2.1 < 0) := by
  rcases hkind with hk1 | hk2
  · have hq := h1 hk1
    subst hq
    exact ⟨le_rfl, fun _ => hdr_fixed d p (by lia), fun a b => absurd b (by lia)⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h2 hk2
    exact ⟨a4, fun _ => by rw [hdr_dyn d p (by lia) a1, a2], fun a _ => absurd a3 (by lia)⟩

theorem take_map (L : List Int) (n : Int) (f : Int → Int) (hn0 : 0 ≤ n) (hn : n ≤ L.length)
    (hf : ∀ k, 0 ≤ k → k < n → L⟦k + 1⟧ = f k) : L.take n.toNat = (irange 0 (n - 1)).map f := by
  apply list_ext_idx
  · rw [List.length_take, List.length_map, length_irange, show n - 1 - 0 + 1 = n by ring]
    exact Nat.min_eq_left (by lia)
  · intro k h1 h2
    have hm : (L.take n.toNat).length ≤ n.toNat := by simp
    have e := idx_irange_map f (a := 0) (b := n - 1) (k := k - 1) (by lia) (by lia)
    rw [show k - 1 - 0 + 1 = k by ring] at e
    rw [e, idx_take L n.toNat k h1 (by lia), ← hf (k - 1) (by lia) (by lia), show k - 1 + 1 = k by ring]

theorem sizes_bounds (d : List Int) (h : Int) (hs : sizesok d h) :
    257 ≤ snlen d h ∧ snlen d h ≤ 286 ∧ 1 ≤ sndist d h ∧ sndist d h ≤ 30 := by
  obtain ⟨_, a, b⟩ := hs
  have c1 := bits_lt d (h + 3) 5
  have c2 := bits_lt d (h + 8) 5
  push_cast at c1 c2
  simp only [snlen, sndist, Specs.inflate_nlen, Specs.inflate_ndist] at *
  lia

theorem ll_fixed (d L : List Int) (h : Int) (hk : bits d (h + 1) 2 = 1) (hL : (L.length : Int) = 288)
    (hf : ∀ k, 0 ≤ k → k < 288 → L⟦k + 1⟧ = fixL k) : L.take (Int.toNat 288) = LLof d h := by
  show _ = Specs.inflate_litlen_lengths d h
  rw [Specs.inflate_litlen_lengths, if_pos (show Specs.inflate_fixed d h from hk)]
  have e := take_map L 288 (fun k => if k < 144 then 8 else if k < 256 then 9 else if k < 280 then 7 else 8)
    (by norm_num) (by lia) (fun k a b => by rw [hf k a b]; rfl)
  rw [show (288 : Int) - 1 = 287 by norm_num] at e
  exact e

theorem dl_fixed (d L : List Int) (h : Int) (hk : bits d (h + 1) 2 = 1) (hL : (L.length : Int) = 32)
    (hf : ∀ k, 0 ≤ k → k < 30 → L⟦k + 1⟧ = 5) : L.take (Int.toNat 30) = DLof d h := by
  show _ = Specs.inflate_dist_lengths d h
  rw [Specs.inflate_dist_lengths, if_pos (show Specs.inflate_fixed d h from hk)]
  have e := take_map L 30 (fun _ => 5) (by norm_num) (by lia) (fun k a b => hf k a b)
  rw [show (30 : Int) - 1 = 29 by norm_num] at e
  exact e

theorem ll_dyn (d L lens : List Int) (h nl : Int) (hk : bits d (h + 1) 2 ≠ 1) (hnl : nl = snlen d h)
    (hs : sizesok d h) (hL : (L.length : Int) = 288) (hc : ∀ k, 0 ≤ k → k < nl → L⟦k + 1⟧ = lens⟦k + 1⟧)
    (hl : ∀ k, 0 ≤ k → k < snlen d h + sndist d h →
      lens⟦k + 1⟧ = sdynlen d h k ∧ 0 ≤ lens⟦k + 1⟧ ∧ lens⟦k + 1⟧ ≤ 15) :
    L.take nl.toNat = LLof d h := by
  obtain ⟨b1, b2, b3, b4⟩ := sizes_bounds d h hs
  subst hnl
  show _ = Specs.inflate_litlen_lengths d h
  rw [Specs.inflate_litlen_lengths, if_neg (show ¬Specs.inflate_fixed d h from hk)]
  exact take_map L _ _ (by lia) (by lia) (fun k a b => by rw [hc k a b, (hl k a (by lia)).1])

theorem dl_dyn (d L lens : List Int) (h nl nd : Int) (hk : bits d (h + 1) 2 ≠ 1) (hnl : nl = snlen d h)
    (hnd : nd = sndist d h) (hs : sizesok d h) (hL : (L.length : Int) = 32)
    (hc : ∀ k, 0 ≤ k → k < nd → L⟦k + 1⟧ = lens⟦nl + k + 1⟧)
    (hl : ∀ k, 0 ≤ k → k < snlen d h + sndist d h →
      lens⟦k + 1⟧ = sdynlen d h k ∧ 0 ≤ lens⟦k + 1⟧ ∧ lens⟦k + 1⟧ ≤ 15) :
    L.take nd.toNat = DLof d h := by
  obtain ⟨b1, b2, b3, b4⟩ := sizes_bounds d h hs
  subst hnl hnd
  show _ = Specs.inflate_dist_lengths d h
  rw [Specs.inflate_dist_lengths, if_neg (show ¬Specs.inflate_fixed d h from hk)]
  exact take_map L _ _ (by lia) (by lia) (fun k a b => by rw [hc k a b, (hl (snlen d h + k) (by lia) (by lia)).1])

theorem arrs6_step {lt dt ls lc ds dc lt' dt' ls' lc' ds' dc' : List Int} (ha : Arrs6 lt dt ls lc ds dc)
    (h1 : lt'.length = lt.length) (h2 : ls'.length = ls.length) (h3 : (lc'.length : Int) = 16)
    (h4 : ∀ x ∈ ls', 0 ≤ x ∧ x < 320) (h5 : dt'.length = dt.length) (h6 : ds'.length = ds.length)
    (h7 : (dc'.length : Int) = 16) (h8 : ∀ x ∈ ds', 0 ≤ x ∧ x < 320) : Arrs6 lt' dt' ls' lc' ds' dc' :=
  ⟨by rw [h1]; exact ha.littab_len, by rw [h5]; exact ha.distab_len, by rw [h2]; exact ha.litsorted_len, h3,
    by rw [h6]; exact ha.distsorted_len, h7, h4, h8⟩

theorem ok0 (r : Int) (h1 : r = 0 ∨ r = -1) (h2 : ¬r < 0) : r = 0 := by lia

theorem code_fixed_ok {kind r : Int} (hk : kind = 1) (hr : r < 0) (hz : ¬kind = 2 → r = 0) : False := by
  have := hz (by lia)
  lia

theorem use_ok {S P : Prop} {kind r : Int} (_hs : r = 0 → S) (h : kind = 2 → (r = 0 ↔ P)) (hk : kind = 2)
    (h1 : r = 0 ∨ r = -1) (h2 : ¬r < 0) : P :=
  (h hk).mp (by lia)

theorem use_fail {P : Prop} {kind r : Int} (h : kind = 2 → (r = 0 ↔ P)) (hk : kind = 2) (hr : r < 0) (hp : P) : False := by
  have := (h hk).mpr hp
  lia

end Inflate
