import Inflate.Copy
import Mathlib.Algebra.Order.BigOperators.Group.List

open Vjl

namespace Inflate

abbrev sstep (d : List Int) (p h n : Int) : Int × Int × Int × Int × Int :=
  Specs.inflate_step d p h n

abbrev ssize (d : List Int) (p h n : Int) : Int := Specs.inflate_size d p h n

abbrev sout (d : List Int) (p h : Int) (o : List Int) : List Int :=
  Specs.inflate_out d p h o

abbrev skind (d : List Int) (p h n : Int) : Int := (sstep d p h n).2.2.1

def Same (d : List Int) (p h : Int) (o : List Int) (p' h' : Int) (o' : List Int) : Prop :=
  ssize d p h o.length = ssize d p' h' o'.length ∧ sout d p h o = sout d p' h' o'

theorem same_refl (d : List Int) (p h : Int) (o : List Int) : Same d p h o p h o := ⟨rfl, rfl⟩

theorem same_trans {d : List Int} {p h p' h' p'' h'' : Int} {o o' o'' : List Int} (a : Same d p h o p' h' o')
    (b : Same d p' h' o' p'' h'' o'') : Same d p h o p'' h'' o'' := ⟨a.1.trans b.1, a.2.trans b.2⟩

theorem size_err (d : List Int) (p h n : Int) (hk : skind d p h n < 0) : ssize d p h n = -1 := by
  unfold ssize
  rw [Specs.inflate_size]
  unfold skind at hk
  rw [if_neg (by lia), if_neg (by lia)]

theorem same_step (d : List Int) (p h : Int) (o : List Int) (s : Int × Int × Int × Int × Int)
    (hs : sstep d p h o.length = s) (hk0 : 0 ≤ s.2.2.1) (hk4 : s.2.2.1 ≠ 4) (hp : p < s.1)
    (hn : s.1 ≤ 8 * d.length) (o' : List Int)
    (hg : Specs.inflate_emit d s.2.2.1 s.2.2.2.1 s.2.2.2.2 o = o')
    (hl : (o'.length : Int) = o.length + Specs.inflate_emitted s.2.2.1 s.2.2.2.1) :
    Same d p h o s.1 s.2.1 o' := by
  unfold sstep at hs
  constructor
  · unfold ssize
    rw [Specs.inflate_size, hs, if_neg hk4, if_pos ⟨hk0, hp, hn⟩, hl]
  · unfold sout
    rw [Specs.inflate_out, hs, if_pos ⟨hk0, hk4, hp, hn⟩, hg]

theorem lbase_spec (i : Int) (h0 : 0 ≤ i) (h : i ≤ 28) : Specs.inflate_length_base i = lbaseL i := by
  interval_cases i <;> rfl

theorem lextra_spec (i : Int) (h0 : 0 ≤ i) (h : i ≤ 28) : Specs.inflate_length_extra i = lextraL i := by
  interval_cases i <;> rfl

theorem dbase_spec (i : Int) (h0 : 0 ≤ i) (h : i ≤ 29) : Specs.inflate_dist_base i = dbaseL i := by
  interval_cases i <;> rfl

theorem dextra_spec (i : Int) (h0 : 0 ≤ i) (h : i ≤ 29) : Specs.inflate_dist_extra i = dextraL i := by
  interval_cases i <;> rfl

abbrev slit (d : List Int) (p h : Int) : Int × Int := Specs.inflate_lit d p h

abbrev sdist (d : List Int) (r h : Int) : Int × Int := Specs.inflate_dist d r h

abbrev LLof (d : List Int) (h : Int) : List Int := Specs.inflate_litlen_lengths d h

abbrev DLof (d : List Int) (h : Int) : List Int := Specs.inflate_dist_lengths d h

def eobNext (d : List Int) (h : Int) : Int := if bit d h = 1 then -2 else -1

def symAt (d : List Int) (p h n : Int) (t : Int × Int) : Int × Int × Int × Int × Int :=
  if t.2 = 0 then Specs.inflate_error p
  else if t.1 < 256 then (p + t.2, h, 1, t.1, 0)
  else if t.1 = 256 then (p + t.2, if bit d h = 1 then -2 else -1, 0, 0, 0)
  else if t.1 > 285 then Specs.inflate_error p
  else Specs.inflate_copy d p (p + t.2) h (t.1 - 257) n

def copyDist (d : List Int) (p r h len n : Int) (u : Int × Int) : Int × Int × Int × Int × Int :=
  if u.2 = 0 ∨ u.1 ≥ 30 then Specs.inflate_error p
  else Specs.inflate_copy_end d p (r + u.2) h len u.1 n

theorem step_sym (d : List Int) (p h n : Int) (hh : 0 ≤ h) : sstep d p h n = symAt d p h n (slit d p h) := by
  unfold sstep
  rw [Specs.inflate_step, if_neg (by lia), if_neg (by lia)]
  rfl

theorem size_of_step_err (d : List Int) (p h n : Int) (he : sstep d p h n = Specs.inflate_error p) :
    ssize d p h n = -1 := by
  apply size_err
  unfold skind
  rw [he]
  simp [Specs.inflate_error]

theorem sem_lit (d : List Int) (p h : Int) (o : List Int) (hh : 0 ≤ h) (s l : Int) (ht : slit d p h = (s, l))
    (hl : 1 ≤ l) (hs0 : 0 ≤ s) (hs : s < 256) (hfit : p + l ≤ 8 * d.length) :
    Same d p h o (p + l) h (o ++ [s]) := by
  have e : sstep d p h o.length = (p + l, h, 1, s, 0) := by
    rw [step_sym _ _ _ _ hh, ht, symAt]
    simp only
    rw [if_neg (by lia), if_pos hs]
  refine same_step d p h o _ e (by simp) (by simp) (by simp; lia) (by simp; lia) (o ++ [s]) ?_ ?_
  · simp [Specs.inflate_emit]
  · simp [Specs.inflate_emitted]

theorem sem_eob (d : List Int) (p h : Int) (o : List Int) (hh : 0 ≤ h) (l : Int) (ht : slit d p h = (256, l))
    (hl : 1 ≤ l) (hfit : p + l ≤ 8 * d.length) :
    Same d p h o (p + l) (eobNext d h) o := by
  have e : sstep d p h o.length = (p + l, eobNext d h, 0, 0, 0) := by
    rw [step_sym _ _ _ _ hh, ht, symAt]
    simp only
    rw [if_neg (by lia), if_neg (by lia), if_pos trivial]
    rfl
  refine same_step d p h o _ e (by simp) (by simp) (by simp; lia) (by simp; lia) o ?_ ?_
  · simp [Specs.inflate_emit]
  · simp [Specs.inflate_emitted]

theorem sem_none (d : List Int) (p h n : Int) (hh : 0 ≤ h) (s : Int) (ht : slit d p h = (s, 0)) :
    ssize d p h n = -1 := by
  apply size_of_step_err
  rw [step_sym _ _ _ _ hh, ht, symAt]
  simp

theorem sem_bad (d : List Int) (p h n : Int) (hh : 0 ≤ h) (s l : Int) (ht : slit d p h = (s, l)) (hl : 1 ≤ l)
    (hs : 285 < s) : ssize d p h n = -1 := by
  apply size_of_step_err
  rw [step_sym _ _ _ _ hh, ht, symAt]
  simp only
  rw [if_neg (by lia), if_neg (by lia), if_neg (by lia), if_pos (by lia)]

theorem step_len (d : List Int) (p h n : Int) (hh : 0 ≤ h) (hp : 0 ≤ p) (s l : Int) (ht : slit d p h = (s, l))
    (hl : 1 ≤ l) (hs0 : 257 ≤ s) (hs : s ≤ 285) :
    sstep d p h n =
      if 8 * d.length < p + l + lextraL (s - 257) then Specs.inflate_error p
      else copyDist d p
        (p + l + lextraL (s - 257)) h (lbaseL (s - 257) + bits d (p + l) (lextraL (s - 257))) n
        (sdist d (p + l + lextraL (s - 257)) h) := by
  have hx := lextra_bound (s - 257) (by lia) (by lia)
  rw [step_sym _ _ _ _ hh, ht, symAt]
  simp only
  rw [if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia),
    Specs.inflate_copy, lextra_spec _ (by lia) (by lia),
    lbase_spec _ (by lia) (by lia), min_eq_left hx.2, copyDist]
  simp only [Specs.inflate_fits]
  by_cases h1 : 8 * (d.length : Int) < p + l + lextraL (s - 257)
  · rw [if_pos (Or.inl (by lia)), if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : (sdist d (p + l + lextraL (s - 257)) h).2 = 0 ∨ (sdist d (p + l + lextraL (s - 257)) h).1 ≥ 30
    · rw [if_pos (Or.inr h2), if_pos h2]
    · rw [if_neg (by lia), if_neg h2]

theorem copy_dist_eq (d : List Int) (p r h len n ds dl : Int) (hdl : 1 ≤ dl) (hds0 : 0 ≤ ds) (hds : ds < 30) (hr : 0 ≤ r) :
    copyDist d p r h len n (ds, dl) =
      if 8 * d.length < r + dl + dextraL ds ∨ n < dbaseL ds + bits d (r + dl) (dextraL ds) then
        Specs.inflate_error p
      else (r + dl + dextraL ds, h, 2, len, dbaseL ds + bits d (r + dl) (dextraL ds)) := by
  have hx := dextra_bound ds hds0 (by lia)
  rw [copyDist]
  simp only
  rw [if_neg (by lia), Specs.inflate_copy_end,
    dextra_spec _ hds0 (by lia), dbase_spec _ hds0 (by lia), min_eq_left hx.2]
  simp only [Specs.inflate_fits]
  by_cases h1 : 8 * (d.length : Int) < r + dl + dextraL ds ∨ n < dbaseL ds + bits d (r + dl) (dextraL ds)
  · rw [if_pos (by lia), if_pos h1]
  · rw [if_neg (by lia), if_neg h1]

theorem copy_dist_bad (d : List Int) (p r h len n ds dl : Int) (hb : dl = 0 ∨ 30 ≤ ds) :
    copyDist d p r h len n (ds, dl) =
      Specs.inflate_error p := by
  rw [copyDist]
  simp only
  rw [if_pos hb]

theorem bits_nonneg (d : List Int) (p n : Int) : 0 ≤ bits d p n := Contract.Library.lsbBits_nonneg d p n

theorem sem_len_ok (d : List Int) (p h : Int) (o : List Int) (hh : 0 ≤ h) (hp : 0 ≤ p) (s l : Int)
    (ht : slit d p h = (s, l)) (hl : 1 ≤ l) (hs0 : 257 ≤ s) (hs : s ≤ 285) (ds dl : Int)
    (hu : sdist d (p + l + lextraL (s - 257)) h = (ds, dl)) (hdl : 1 ≤ dl) (hds0 : 0 ≤ ds) (hds : ds < 30)
    (hf1 : p + l + lextraL (s - 257) ≤ 8 * d.length)
    (hf2 : p + l + lextraL (s - 257) + dl + dextraL ds ≤ 8 * d.length)
    (hn : dbaseL ds + bits d (p + l + lextraL (s - 257) + dl) (dextraL ds) ≤ o.length) :
    Same d p h o (p + l + lextraL (s - 257) + dl + dextraL ds) h
      (lzc o (dbaseL ds + bits d (p + l + lextraL (s - 257) + dl) (dextraL ds))
        (lbaseL (s - 257) + bits d (p + l) (lextraL (s - 257))).toNat) := by
  have hx := lextra_bound (s - 257) (by lia) (by lia)
  have hb := lbase_bound (s - 257) (by lia) (by lia)
  have hdb := dbase_bound ds hds0 (by lia)
  have hdx := dextra_bound ds hds0 (by lia)
  have hb1 := bits_nonneg d (p + l) (lextraL (s - 257))
  have hb2 := bits_nonneg d (p + l + lextraL (s - 257) + dl) (dextraL ds)
  have e := step_len d p h o.length hh hp s l ht hl hs0 hs
  rw [if_neg (by lia), hu, copy_dist_eq _ _ _ _ _ _ _ _ hdl hds0 hds (by lia), if_neg (by lia)] at e
  refine same_step d p h o _ e (by simp) (by simp) (by simp only; lia) (by simp only; lia) _ ?_ ?_
  · simp only [Specs.inflate_emit]
    rw [if_neg (by lia), if_pos trivial, repeat_eq _ _ _ (by lia) hn]
  · simp only [Specs.inflate_emitted]
    rw [if_neg (by lia), if_pos (by lia), lzc_length]
    push_cast
    lia

theorem sem_len_err (d : List Int) (p h n : Int) (hh : 0 ≤ h) (hp : 0 ≤ p) (s l : Int)
    (ht : slit d p h = (s, l)) (hl : 1 ≤ l) (hs0 : 257 ≤ s) (hs : s ≤ 285)
    (herr : 8 * d.length < p + l + lextraL (s - 257) ∨
      ((sdist d (p + l + lextraL (s - 257)) h).2 = 0 ∨ 30 ≤ (sdist d (p + l + lextraL (s - 257)) h).1) ∨
      (1 ≤ (sdist d (p + l + lextraL (s - 257)) h).2 ∧ 0 ≤ (sdist d (p + l + lextraL (s - 257)) h).1 ∧
        (sdist d (p + l + lextraL (s - 257)) h).1 < 30 ∧
        (8 * d.length < p + l + lextraL (s - 257) + (sdist d (p + l + lextraL (s - 257)) h).2 +
            dextraL (sdist d (p + l + lextraL (s - 257)) h).1 ∨
          n < dbaseL (sdist d (p + l + lextraL (s - 257)) h).1 +
            bits d (p + l + lextraL (s - 257) + (sdist d (p + l + lextraL (s - 257)) h).2)
              (dextraL (sdist d (p + l + lextraL (s - 257)) h).1)))) :
    ssize d p h n = -1 := by
  have hx := lextra_bound (s - 257) (by lia) (by lia)
  apply size_of_step_err
  rw [step_len d p h n hh hp s l ht hl hs0 hs]
  rcases herr with h1 | h2 | ⟨h3, h4, h5, h6⟩
  · rw [if_pos h1]
  · by_cases h1 : 8 * (d.length : Int) < p + l + lextraL (s - 257)
    · rw [if_pos h1]
    · rw [if_neg h1]
      revert h2
      obtain ⟨ds, dl⟩ := sdist d (p + l + lextraL (s - 257)) h
      intro h2
      exact copy_dist_bad _ _ _ _ _ _ _ _ h2
  · by_cases h1 : 8 * (d.length : Int) < p + l + lextraL (s - 257)
    · rw [if_pos h1]
    · rw [if_neg h1]
      revert h3 h4 h5 h6
      obtain ⟨ds, dl⟩ := sdist d (p + l + lextraL (s - 257)) h
      intro h3 h4 h5 h6
      simp only at h3 h4 h5 h6
      rw [copy_dist_eq _ _ _ _ _ _ _ _ h3 h4 h5 (by lia), if_pos h6]

theorem emit_nonneg (d : List Int) (p h n : Int) (hk : skind d p h n = 2 ∨ skind d p h n = 3) :
    0 ≤ (sstep d p h n).2.2.2.1 := by
  unfold skind sstep at *
  simp only [Specs.inflate_step, Specs.inflate_header,
    Specs.inflate_stored, Specs.inflate_symbol,
    Specs.inflate_copy,
    Specs.inflate_copy_end, Specs.inflate_error] at hk ⊢
  generalize Specs.inflate_lit d p h = t at hk ⊢
  split_ifs at hk ⊢ <;> simp only at hk ⊢ <;> first
    | lia
    | exact bits_nonneg _ _ _
    | (rw [lbase_spec _ (by lia) (by lia)]
       exact add_nonneg (by have := lbase_bound (t.1 - 257) (by lia) (by lia); lia) (bits_nonneg _ _ _))

theorem size_ge (d : List Int) (p h n : Int) (hs : ssize d p h n ≠ -1) : n ≤ ssize d p h n := by
  unfold ssize at *
  rw [Specs.inflate_size] at *
  split_ifs at hs ⊢ with h4 hv
  · lia
  · have ih := size_ge d _ _ _ hs
    have he : 0 ≤ Specs.inflate_emitted (sstep d p h n).2.2.1 (sstep d p h n).2.2.2.1 := by
      unfold Specs.inflate_emitted
      split_ifs with h1 h2
      · lia
      · exact emit_nonneg d p h n h2
      · lia
    lia
  · exact absurd rfl hs
termination_by (8 * (d.length : Int) - p).toNat
decreasing_by lia

def outOf (buf : List Int) (nin op : Int) : List Int := (buf.drop nin.toNat).take (op - nin - 1).toNat

structure Rel (d : List Int) (nin p0 h0 : Int) (o0 : List Int) (p h : Int) (o : List Int) : Prop where
  mono : p0 ≤ p
  live : p ≤ 8 * nin → Same d p0 h0 o0 p h o
  dead : 8 * nin < p → p0 ≤ 8 * nin → ssize d p0 h0 o0.length = -1

structure SymTabs (tab sorted count : List Int) (kind : Int) (tb : Nat) : Prop where
  tab_len : (tab.length : Int) = 2 ^ tb
  tab_eq : ∀ t : Nat, t < 2 ^ tb → tab⟦(t : Int) + 1⟧ = tabE kind (idec count sorted t 1 tb)
  count_len : (count.length : Int) = 16
  count_bd : ∀ l : Int, 0 ≤ l → l ≤ 15 → 0 ≤ count⟦l + 1⟧ ∧ count⟦l + 1⟧ ≤ 320
  start : startC count 16 ≤ sorted.length
  sorted_len : (sorted.length : Int) ≤ 320
  sorted_sym : ∀ x ∈ sorted, 0 ≤ x ∧ x < 320

structure BlockTabs (d : List Int) (h : Int) (littab distab litsorted litcount distsorted distcount : List Int) :
    Prop where
  hh : 0 ≤ h
  lit_canon : Canon (LLof d h) litcount litsorted
  dist_canon : Canon (DLof d h) distcount distsorted
  lit : SymTabs littab litsorted litcount 0 11
  dist : SymTabs distab distsorted distcount 1 8

def ldX (e : Int) : Int := e / 1024 % 32

def ldR (dc ds : List Int) (bb e : Int) : Int × Int := idec dc ds (bb.toNat / 2 ^ (ldX e).toNat) 1 15

def ldLen (bb e : Int) : Int := e / 65536 + ((bb.toNat % 2 ^ (ldX e).toNat : Nat) : Int)

def ldUsed (dc ds : List Int) (bb e : Int) : Int := ldX e + (ldR dc ds bb e).2 + dextraL (ldR dc ds bb e).1

def ldDist (dc ds : List Int) (bb e : Int) : Int :=
  dbaseL (ldR dc ds bb e).1 +
    ((bb.toNat / 2 ^ (ldX e).toNat / 2 ^ (ldR dc ds bb e).2.toNat % 2 ^ (dextraL (ldR dc ds bb e).1).toNat : Nat) : Int)

def Fails (d : List Int) (nin cap p h : Int) (o : List Int) : Prop :=
  p ≤ 8 * nin → ssize d p h o.length = -1 ∨ cap < ssize d p h o.length

structure BlockLoop (buf old_buf : List Int) (nin ip0 cnt0 op0 bb ip cnt op hdr lim : Int) : Prop where
  len : buf.length = old_buf.length
  lim_eq : lim = buf.length
  input : buf.take nin.toNat = old_buf.take nin.toNat
  window : Window (old_buf.take nin.toNat) bb ip cnt
  ip_le : ip ≤ nin + 64
  op_low : nin + 1 ≤ op
  op_high : op ≤ buf.length + 1
  rel : Rel (old_buf.take nin.toNat) nin (8 * (ip0 - 1) - cnt0) hdr (outOf old_buf nin op0) (8 * (ip - 1) - cnt) hdr
    (outOf buf nin op)

theorem tabE1_fields (r : Int × Int) (hv : r = (-1, 0) ∨ (0 ≤ r.1 ∧ r.1 < 320 ∧ 1 ≤ r.2 ∧ r.2 ≤ 15)) :
    0 ≤ tabE 1 r ∧ tabE 1 r < 2 ^ 32 ∧ tabE 1 r % 32 = r.2 ∧
      (r.2 ≠ 0 → tabE 1 r / 256 % 4 = if r.1 < 30 then 0 else 3) ∧
      (r.2 ≠ 0 → r.1 < 30 → tabE 1 r / 1024 % 32 = dextraL r.1 ∧ tabE 1 r / 65536 = dbaseL r.1) := by
  rcases hv with rfl | ⟨h1, h2, h3, h4⟩
  · simp [tabE]
  · unfold tabE entryOf distE
    rw [if_neg (by lia), if_neg (by decide), if_pos rfl]
    by_cases hs : r.1 < 30
    · have := dbase_bound r.1 h1 (by lia)
      have := dextra_bound r.1 h1 (by lia)
      rw [if_pos hs, if_pos hs]
      refine ⟨by lia, by norm_num; lia, by lia, fun _ => by lia, fun _ _ => ⟨by lia, by lia⟩⟩
    · rw [if_neg hs, if_neg hs]
      refine ⟨by lia, by norm_num; lia, by lia, fun _ => by lia, fun _ h => absurd h hs⟩

theorem ldX_eq (e : Int) (h0 : 0 ≤ e) (h : e < 2 ^ 32) :
    IntTy.u32.wrap (BitOp.apply .u32 .and (IntTy.u32.wrap (BitOp.apply .u32 .lshr e 10)) 31) = ldX e := by
  have hq0 : 0 ≤ e / 1024 := Int.ediv_nonneg h0 (by lia)
  have hq : e / 1024 < 2 ^ 32 := by have := Int.ediv_le_self 1024 h0; lia
  rw [lshr_u32 _ _ h0 h (by lia) (by lia), show (31 : Int) = 2 ^ 5 - 1 by norm_num,
    and_low_u32 _ (by norm_num; exact hq0) (by norm_num at hq ⊢; lia) 5 (by lia)]
  rfl

theorem ldX_bound (e : Int) : 0 ≤ ldX e ∧ ldX e < 32 := by unfold ldX; lia

theorem lshr64n (N : Nat) (k : Int) (h : N < 2 ^ 64) (hk0 : 0 ≤ k) (hk : k < 64) :
    IntTy.u64.wrap (BitOp.apply .u64 .lshr (N : Int) (IntTy.u8.wrap k)) = ((N / 2 ^ k.toNat : Nat) : Int) := by
  rw [u8_wrap_of _ hk0 (by lia), lshr_u64 _ _ (by lia) (by exact_mod_cast h) hk0 hk, Int.toNat_natCast]

theorem u64_in {x : Int} (h0 : 0 ≤ x) (h : x < 2 ^ 64) : IntTy.u64.InRange x := by
  simp only [IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, Bool.false_eq_true, if_false]
  constructor <;> lia

theorem shl1_u64 (y : Int) (hy0 : 0 ≤ y) (hy : y < 63) :
    IntTy.u64.wrap (BitOp.apply .u64 .shl 1 (IntTy.u8.wrap y)) = 2 ^ y.toNat := by
  have hp : (2 : Int) ^ y.toNat ≤ 2 ^ 62 := pow_le_pow_right₀ (by lia) (by lia)
  rw [u8_wrap_of _ hy0 (by lia), shl_u64 _ _ hy0 (by lia), one_mul, Int.emod_eq_of_lt (by positivity) (by lia)]

theorem rel_step {d : List Int} {nin p0 h0 p h p' h' : Int} {o0 o o' : List Int}
    (r : Rel d nin p0 h0 o0 p h o) (hpp : p ≤ p')
    (hstep : p ≤ 8 * nin → (p' ≤ 8 * nin → Same d p h o p' h' o') ∧ (8 * nin < p' → ssize d p h o.length = -1)) :
    Rel d nin p0 h0 o0 p' h' o' := by
  refine ⟨le_trans r.mono hpp, fun h1 => ?_, fun h1 h2 => ?_⟩
  · have hp : p ≤ 8 * nin := by lia
    exact same_trans (r.live hp) ((hstep hp).1 h1)
  · by_cases hp : p ≤ 8 * nin
    · rw [(r.live hp).1]; exact (hstep hp).2 h1
    · exact r.dead (by lia) h2

theorem fail_from {d : List Int} {nin cap p0 h0 p h : Int} {o0 o : List Int} (r : Rel d nin p0 h0 o0 p h o)
    (hf : p ≤ 8 * nin → ssize d p h o.length = -1 ∨ cap < ssize d p h o.length) : Fails d nin cap p0 h0 o0 := by
  intro h0p
  by_cases hp : p ≤ 8 * nin
  · rw [(r.live hp).1]; exact hf hp
  · left; exact r.dead (by lia) h0p

theorem lit_link (d : List Int) (p h : Int) (C S : List Int) (hc : Canon (LLof d h) C S) (w : Nat) (hw : 15 ≤ w)
    (hp : 0 ≤ p) :
    slit d p h = if p + (idec C S (streamBits d p w) 1 15).2 ≤ 8 * d.length then idec C S (streamBits d p w) 1 15
      else (-1, 0) := by
  unfold slit Specs.inflate_lit
  have := hdecode_eq d p (LLof d h) w hw hp 1 le_rfl
  unfold hdecode at this
  rw [show ((1 : Nat) : Int) = 1 by rfl] at this
  rw [this, idec_eq _ _ _ hc _ _ le_rfl]

theorem dist_link (d : List Int) (r h : Int) (C S : List Int) (hc : Canon (DLof d h) C S) (w : Nat) (hw : 15 ≤ w)
    (hr : 0 ≤ r) :
    sdist d r h = if r + (idec C S (streamBits d r w) 1 15).2 ≤ 8 * d.length then idec C S (streamBits d r w) 1 15
      else (-1, 0) := by
  unfold sdist Specs.inflate_dist
  have := hdecode_eq d r (DLof d h) w hw hr 1 le_rfl
  unfold hdecode at this
  rw [show ((1 : Nat) : Int) = 1 by rfl] at this
  rw [this, idec_eq _ _ _ hc _ _ le_rfl]

theorem tr_lit (d : List Int) (p h : Int) (o : List Int) (hh : 0 ≤ h) (hp : 0 ≤ p) (s l : Int)
    (ht : slit d p h = if p + l ≤ 8 * d.length then (s, l) else (-1, 0)) (hl : 1 ≤ l) (hs0 : 0 ≤ s) (hs : s < 256) :
    (p + l ≤ 8 * d.length → Same d p h o (p + l) h (o ++ [s])) ∧
      (8 * d.length < p + l → ssize d p h o.length = -1) := by
  constructor
  · intro hf
    rw [if_pos hf] at ht
    exact sem_lit d p h o hh s l ht hl hs0 hs hf
  · intro hf
    rw [if_neg (by lia)] at ht
    exact sem_none d p h o.length hh (-1) ht

theorem tr_eob (d : List Int) (p h : Int) (o : List Int) (hh : 0 ≤ h) (l : Int)
    (ht : slit d p h = if p + l ≤ 8 * d.length then (256, l) else (-1, 0)) (hl : 1 ≤ l) :
    (p + l ≤ 8 * d.length → Same d p h o (p + l) (eobNext d h) o) ∧
      (8 * d.length < p + l → ssize d p h o.length = -1) := by
  constructor
  · intro hf
    rw [if_pos hf] at ht
    exact sem_eob d p h o hh l ht hl hf
  · intro hf
    rw [if_neg (by lia)] at ht
    exact sem_none d p h o.length hh (-1) ht

theorem tr_bad (d : List Int) (p h n : Int) (hh : 0 ≤ h) (s l : Int)
    (ht : slit d p h = if p + l ≤ 8 * d.length then (s, l) else (-1, 0)) (hb : l = 0 ∨ (1 ≤ l ∧ 285 < s)) :
    ssize d p h n = -1 := by
  by_cases hf : p + l ≤ 8 * d.length
  · rw [if_pos hf] at ht
    rcases hb with h0 | ⟨h1, h2⟩
    · rw [h0] at ht; exact sem_none d p h n hh s ht
    · exact sem_bad d p h n hh s l ht h1 h2
  · rw [if_neg hf] at ht
    exact sem_none d p h n hh (-1) ht

theorem dextra_nonneg (i : Int) : 0 ≤ dextraL i := by unfold dextraL; split <;> lia

theorem tr_len (d : List Int) (p h : Int) (o : List Int) (hh : 0 ≤ h) (hp : 0 ≤ p) (s l : Int)
    (ht : slit d p h = if p + l ≤ 8 * d.length then (s, l) else (-1, 0)) (hl : 1 ≤ l) (hs0 : 257 ≤ s) (hs : s ≤ 285)
    (DC DS : List Int) (hc : Canon (DLof d h) DC DS) (hDS : ∀ x ∈ DS, 0 ≤ x ∧ x < 320) (w : Nat)
    (hw : (lextraL (s - 257)).toNat + 15 ≤ w)
    (r : Int × Int) (hr : r = idec DC DS (streamBits d (p + l) w / 2 ^ (lextraL (s - 257)).toNat) 1 15) :
    ((r.2 ≠ 0 ∧ r.1 < 30) →
        (p + l + lextraL (s - 257) + r.2 + dextraL r.1 ≤ 8 * d.length →
          dbaseL r.1 + bits d (p + l + lextraL (s - 257) + r.2) (dextraL r.1) ≤ o.length →
          Same d p h o (p + l + lextraL (s - 257) + r.2 + dextraL r.1) h
            (lzc o (dbaseL r.1 + bits d (p + l + lextraL (s - 257) + r.2) (dextraL r.1))
              (lbaseL (s - 257) + bits d (p + l) (lextraL (s - 257))).toNat)) ∧
        (8 * d.length < p + l + lextraL (s - 257) + r.2 + dextraL r.1 ∨
          (o.length : Int) < dbaseL r.1 + bits d (p + l + lextraL (s - 257) + r.2) (dextraL r.1) →
          ssize d p h o.length = -1)) ∧
      (¬(r.2 ≠ 0 ∧ r.1 < 30) → ssize d p h o.length = -1) := by
  have hx := lextra_bound (s - 257) (by lia) (by lia)
  have hdx := dextra_nonneg r.1
  have hdiv : streamBits d (p + l) w / 2 ^ (lextraL (s - 257)).toNat =
      streamBits d (p + l + lextraL (s - 257)) (w - (lextraL (s - 257)).toNat) := by
    rw [streamBits_div _ _ _ _ (by lia), show p + l + (((lextraL (s - 257)).toNat : Nat) : Int) = p + l + lextraL (s - 257) by lia]
  rw [hdiv] at hr
  have hv := idec_val DC DS hDS (streamBits d (p + l + lextraL (s - 257)) (w - (lextraL (s - 257)).toNat)) 1 15
  rw [← hr] at hv
  have hr2 : 0 ≤ r.2 := by rcases hv with h | h; rw [h]; lia
  have hlink := dist_link d (p + l + lextraL (s - 257)) h DC DS hc (w - (lextraL (s - 257)).toNat) (by lia) (by lia)
  rw [← hr] at hlink
  by_cases hq : p + l ≤ 8 * d.length
  · rw [if_pos hq] at ht
    have herr := fun n hn => sem_len_err d p h n hh hp s l ht hl hs0 hs hn
    by_cases hqx : p + l + lextraL (s - 257) ≤ 8 * d.length
    · by_cases hqr : p + l + lextraL (s - 257) + r.2 ≤ 8 * d.length
      · rw [if_pos hqr] at hlink
        refine ⟨fun ⟨h1, h2⟩ => ⟨fun he hd => ?_, fun hb => ?_⟩, fun hb => ?_⟩
        · have hv' : 0 ≤ r.1 ∧ 1 ≤ r.2 := by
            rcases hv with hv | hv
            · rw [hv] at h1; exact absurd rfl h1
            · exact ⟨hv.1, hv.2.2.1⟩
          exact sem_len_ok d p h o hh hp s l ht hl hs0 hs r.1 r.2 (by rw [hlink]) hv'.2 hv'.1 h2 hqx he hd
        · have hv' : 0 ≤ r.1 ∧ 1 ≤ r.2 := by
            rcases hv with hv | hv
            · rw [hv] at h1; exact absurd rfl h1
            · exact ⟨hv.1, hv.2.2.1⟩
          apply herr
          right; right
          rw [hlink]
          exact ⟨hv'.2, hv'.1, h2, hb⟩
        · apply herr
          right; left
          rw [hlink]
          by_cases h1 : r.2 = 0
          · left; exact h1
          · right; lia
      · rw [if_neg hqr] at hlink
        have hbad : ssize d p h o.length = -1 := herr _ (Or.inr (Or.inl (Or.inl (by rw [hlink]))))
        refine ⟨fun _ => ⟨fun he _ => ?_, fun _ => hbad⟩, fun _ => hbad⟩
        exfalso; lia
    · have hbad : ssize d p h o.length = -1 := herr _ (Or.inl (by lia))
      refine ⟨fun _ => ⟨fun he _ => ?_, fun _ => hbad⟩, fun _ => hbad⟩
      exfalso; lia
  · rw [if_neg hq] at ht
    have hn := sem_none d p h o.length hh (-1) ht
    refine ⟨fun _ => ⟨fun he _ => ?_, fun _ => hn⟩, fun _ => hn⟩
    exfalso; lia

def ordK (j : Int) : Int :=
  if j = 0 then 16 else if j = 1 then 17 else if j = 2 then 18 else if j = 3 then 0
  else if j % 2 = 0 then 8 + (j - 4) / 2 else 7 - (j - 4) / 2

def clsum (d : List Int) (q0 : Int) : Nat → Int → Int
  | 0, _ => 0
  | j + 1, k => clsum d q0 j k + (if ordK j = k then bits d (q0 + 3 * j) 3 else 0)

structure ClZero (cllens : List Int) (j : Int) : Prop where
  len : (cllens.length : Int) = 19
  low : 0 ≤ j
  high : j ≤ 19
  zero : ∀ k, 0 ≤ k → k < j → cllens⟦k + 1⟧ = 0

structure ClLoop (buf : List Int) (nin : Int) (cllens : List Int) (bb ip cnt ip0 cnt0 j ncode : Int) : Prop where
  len : (cllens.length : Int) = 19
  low : 0 ≤ j
  high : j ≤ ncode
  window : Window (buf.take nin.toNat) bb ip cnt
  pos : 8 * (ip - 1) - cnt = 8 * (ip0 - 1) - cnt0 + 3 * j
  ipb : ip ≤ ip0 + 7 * j
  vals : ∀ k, 0 ≤ k → k ≤ 18 → cllens⟦k + 1⟧ = clsum (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0) j.toNat k
  small : ∀ k, 1 ≤ k → k ≤ 19 → 0 ≤ cllens⟦k⟧ ∧ cllens⟦k⟧ ≤ 7

end Inflate
