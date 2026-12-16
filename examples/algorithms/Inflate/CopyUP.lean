import Inflate.Program

open Vjl Vjl.Logic

namespace Inflate

theorem take_lzc_prefix (buf X : List Int) (op dist len : Int) (a : Nat) (hX : (X.length : Int) = op - 1)
    (hl : 0 ≤ len) (ha : len ≤ a) (hb : op - 1 + a ≤ buf.length)
    (h : buf.take (op - 1 + a).toNat = lzc X dist a) :
    buf.take (op - 1 + len).toNat = lzc X dist len.toNat := by
  have h' := congrArg (List.take (op - 1 + len).toNat) h
  rw [List.take_take, Nat.min_eq_left (by vjl_lia)] at h'
  rw [h']
  conv_rhs => rw [← lzc_take _ dist a len.toNat (by vjl_lia)]
  congr 1
  vjl_lia

theorem copy_two (buf X : List Int) (o op dist s1 s2 : Int) (a : Nat) (hs1 : s1 = o - dist) (hs2 : s2 = o + 8 - dist)
    (hb : ∀ x ∈ buf, IntTy.u8.InRange x)
    (hX : (X.length : Int) = op - 1) (ha : (a : Int) = o - op) (hop : 1 ≤ op) (hd : 8 ≤ dist) (hdo : dist ≤ op - 1)
    (hfit : o + 15 ≤ buf.length) (hpre : buf.take (o - 1).toNat = lzc X dist a)
    (hb1 : ∀ x ∈ store8 buf o (streamBits buf (8 * (s1 - 1)) 64), IntTy.u8.InRange x) :
    (store8 (store8 buf o (streamBits buf (8 * (s1 - 1)) 64)) (o + 8)
        (streamBits (store8 buf o (streamBits buf (8 * (s1 - 1)) 64)) (8 * (s2 - 1)) 64)).take
        (o + 16 - 1).toNat = lzc X dist (a + 16) ∧
      (store8 (store8 buf o (streamBits buf (8 * (s1 - 1)) 64)) (o + 8)
        (streamBits (store8 buf o (streamBits buf (8 * (s1 - 1)) 64)) (8 * (s2 - 1)) 64)).length = buf.length := by
  subst hs1 hs2
  have c1 := copy_chunk buf X o op dist a hb hX ha hop hd hdo (by vjl_lia) hpre
  have l1 := store8_len buf o (streamBits buf (8 * (o - dist - 1)) 64)
  have c2 := copy_chunk _ X (o + 8) op dist (a + 8) hb1 hX (by vjl_lia) hop hd hdo (by rw [l1]; vjl_lia) c1
  rw [show o + 8 + 8 - 1 = o + 16 - 1 by ring] at c2
  exact ⟨c2, by rw [store8_len, l1]⟩

theorem rot_bcast (b : Int) (h0 : 0 ≤ b) (h1 : b < 256) :
    IntTy.u64.wrap (BitOp.apply .u64 .or (IntTy.u64.wrap (BitOp.apply .u64 .shl (b * 72340172838076673) 8))
      (IntTy.u64.wrap (BitOp.apply .u64 .lshr (b * 72340172838076673) 56))) = b * 72340172838076673 := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, b = n := ⟨b.toNat, by vjl_lia⟩
  have hn : n < 256 := by vjl_lia
  have hA : (n : Int) * 72340172838076673 * 2 ^ (8 : Int).toNat % 2 ^ 64 =
      ((n * 282578800148737 * 2 ^ 8 : Nat) : Int) := by
    push_cast
    norm_num
    vjl_lia
  have hB : (((n : Int) * 72340172838076673).toNat / 2 ^ (56 : Int).toNat : Nat) = n := by
    rw [show ((n : Int) * 72340172838076673).toNat = n * 72340172838076673 by vjl_lia]
    norm_num
    vjl_lia
  rw [shl_u64 _ _ (by norm_num) (by norm_num), lshr_u64 _ _ (by positivity) (by vjl_lia) (by norm_num) (by norm_num),
    hA, hB, or_u64 _ _ (by vjl_lia) (by vjl_lia), nat_or_add _ _ 8 (by vjl_lia)]
  push_cast
  ring

set_option maxHeartbeats 800000 in
theorem inflate_copy_u__inbounds!.proof : inflate_copy_u__inbounds!.Obligations := by
  vjl_auto2
  all_goals try (first | (rw [sub_self]; rfl) | (rw [add_zero]; rfl))
  case «inflate_copy_u__inbounds!.entry.inv.loop1.prefix_eq» =>
    subst_vars
    simp only [Obl]
    rw [show op + 24 - 8 - op = (16 : Int) by ring, show op + 24 - 8 - 1 = op + 16 - 1 by ring]
    exact (copy_two buf (buf.take (op - 1).toNat) op op dist (op - dist) (op - dist + 8) 0 rfl (by ring) buf_elems
      (by rw [List.length_take, Nat.min_eq_left (by vjl_lia)]; vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia) rfl buf'_1_elems).1
  case «inflate_copy_u__inbounds!.entry.post().2» =>
    subst_vars
    simp only [Obl]
    have := copy_two buf (buf.take (op - 1).toNat) op op dist (op - dist) (op - dist + 8) 0 rfl (by ring) buf_elems
      (by rw [List.length_take, Nat.min_eq_left (by vjl_lia)]; vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia) rfl buf'_1_elems
    exact take_lzc_prefix _ _ op dist len 16 (by rw [List.length_take, Nat.min_eq_left (by vjl_lia)]; vjl_lia) (by vjl_lia)
      (by vjl_lia) (by rw [this.2]; vjl_lia) (by rw [show op - 1 + ((16 : Nat) : Int) = op + 16 - 1 by push_cast; ring]; exact this.1)
  case «inflate_copy_u__inbounds!.loop1.inv.loop1.prefix_eq» =>
    subst_vars
    simp only [Obl]
    have h := (copy_two buf _ (o - 8) op dist (o - 8 - dist) (o - dist) (o - 8 - op).toNat rfl (by ring) buf_elems
      (by rw [List.length_take, Nat.min_eq_left (by vjl_lia)]; vjl_lia) (by vjl_lia) (by vjl_lia) far (by vjl_lia) (by vjl_lia) prefix_eq buf'_1_elems).1
    rw [show o - 8 + 8 = o by ring, show o - 8 + 16 - 1 = o + 16 - 8 - 1 by ring,
      show (o - 8 - op).toNat + 16 = (o + 16 - 8 - op).toNat by vjl_lia] at h
    exact h
  case «inflate_copy_u__inbounds!.loop1.post().2» =>
    simp only [Obl]
    exact take_lzc_prefix buf _ op dist len (o - 8 - op).toNat (by rw [List.length_take, Nat.min_eq_left (by vjl_lia)]; vjl_lia)
      (by vjl_lia) (by vjl_lia) (by vjl_lia) (by rw [show op - 1 + ((o - 8 - op).toNat : Int) = o - 8 - 1 by vjl_lia]; exact prefix_eq)
  case «inflate_copy_u__inbounds!.loop2.inv.loop2.val» =>
    simp only [Obl]
    rw [val]
    exact rot_bcast _ byte0 byte1
  case «inflate_copy_u__inbounds!.loop2.inv.loop2.prefix_eq» =>
    simp only [Obl]
    rw [inflate_store__inbounds!_post, val, show o + 8 - op = (o - op) + 8 by ring, show ((o - op) + 8).toNat = (o - op).toNat + 8 by vjl_lia]
    exact copy_run buf _ o op (o - op).toNat (by rw [List.length_take, Nat.min_eq_left (by vjl_lia)]; vjl_lia) (by vjl_lia) far
      (by vjl_lia) byte0 byte1 prefix_eq
  case «inflate_copy_u__inbounds!.loop2.post().2» =>
    subst one
    simp only [Obl]
    exact take_lzc_prefix buf _ op 1 len (o - op).toNat (by rw [List.length_take, Nat.min_eq_left (by vjl_lia)]; vjl_lia)
      (by vjl_lia) (by vjl_lia) (by vjl_lia) (by rw [show op - 1 + ((o - op).toNat : Int) = o - 1 by vjl_lia]; exact prefix_eq)
  case «inflate_copy_u__inbounds!.loop3.inv.loop3.prefix_eq» =>
    simp only [Obl]
    rw [inflate_store__inbounds!_post, show o + dist - op = (o - op) + dist by ring, show ((o - op) + dist).toNat = (o - op).toNat + dist.toNat by vjl_lia]
    exact copy_stride buf _ o op dist v (o - op).toNat (by rw [List.length_take, Nat.min_eq_left (by vjl_lia)]; vjl_lia)
      (by vjl_lia) (by rw [show ((o - op).toNat : Int) = o - op by vjl_lia]; exact period) (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia)
      (by vjl_lia) val prefix_eq
  case «inflate_copy_u__inbounds!.loop3.inv.loop3.period» =>
    simp only [Obl]
    rw [show o + dist - op = (o - op) + dist * 1 by ring, Int.add_mul_emod_self_left]
    exact period
  case «inflate_copy_u__inbounds!.loop3.post().2» =>
    simp only [Obl]
    exact take_lzc_prefix buf _ op dist len (o - op).toNat (by rw [List.length_take, Nat.min_eq_left (by vjl_lia)]; vjl_lia)
      (by vjl_lia) (by vjl_lia) (by vjl_lia) (by rw [show op - 1 + ((o - op).toNat : Int) = o - 1 by vjl_lia]; exact prefix_eq)
  case «inflate_copy_u__inbounds!.entry.inv.loop3.val» =>
    subst_vars
    simp only [Obl]
    intro j hj
    rw [load_byte buf buf_elems (op - dist) j (by vjl_lia) (by vjl_lia) (by vjl_lia), take_idx' _ _ _ (by vjl_lia) (by vjl_lia) (by vjl_lia)]
  all_goals try (
    subst_vars
    simp only [Obl, store8_len] at *
    try first | rfl | exact len_eq | exact fits | vjl_lia
    done)
  all_goals
    try (obtain ⟨b0, b1⟩ := u8_idx buf buf_elems (op - 1) (by vjl_lia) (by vjl_lia))
    try simp only [Obl]
    try rw [take_idx' _ _ _ (by vjl_lia) (by vjl_lia) le_rfl]
  all_goals try vjl_unwrap
  all_goals first
    | exact ⟨by vjl_lia, by vjl_lia⟩
    | rfl
    | vjl_lia
    | (simp only [IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, Bool.false_eq_true, if_false]
       constructor <;> vjl_lia)

end Inflate
