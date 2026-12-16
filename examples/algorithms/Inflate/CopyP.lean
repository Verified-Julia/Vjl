import Inflate.Program

open Vjl Vjl.Logic

namespace Inflate

theorem inflate_store__inbounds!.proof : inflate_store__inbounds!.Obligations := by
  vjl_auto2
  have hx : 0 ≤ x ∧ x < 2 ^ 64 := by
    simp only [IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, Bool.false_eq_true, if_false] at x_range
    constructor <;> vjl_lia
  rw [u8_mod, u8_lshr _ hx.1 hx.2 _ (by vjl_lia) (by vjl_lia), u8_lshr _ hx.1 hx.2 _ (by vjl_lia) (by vjl_lia),
    u8_lshr _ hx.1 hx.2 _ (by vjl_lia) (by vjl_lia), u8_lshr _ hx.1 hx.2 _ (by vjl_lia) (by vjl_lia),
    u8_lshr _ hx.1 hx.2 _ (by vjl_lia) (by vjl_lia), u8_lshr _ hx.1 hx.2 _ (by vjl_lia) (by vjl_lia),
    u8_lshr _ hx.1 hx.2 _ (by vjl_lia) (by vjl_lia)]
  rfl

theorem inflate_copy__inbounds!.proof : inflate_copy__inbounds!.Obligations := by
  vjl_auto2
  all_goals try (first | (rw [sub_self]; rfl) | (rw [add_zero]; rfl))
  case «inflate_copy__inbounds!.loop1.inv.loop1.len_eq» =>
    rw [inflate_store__inbounds!_post, store8_len, len_eq]
  case «inflate_copy__inbounds!.loop1.inv.loop1.fits» =>
    rw [inflate_store__inbounds!_post, store8_len]; exact fits
  case «inflate_copy__inbounds!.loop1.inv.loop1.prefix_eq» =>
    rw [inflate_store__inbounds!_post, inflate_load__inbounds_post, src_eq, show o + 8 - op = (o - op) + 8 by ring, show ((o - op) + 8).toNat = (o - op).toNat + 8 by vjl_lia]
    refine copy_chunk buf _ o op dist (o - op).toNat buf_elems ?_ (by vjl_lia) (by vjl_lia) far (by vjl_lia) (by vjl_lia) prefix_eq
    rw [List.length_take, Nat.min_eq_left (by vjl_lia)]; vjl_lia
  case «inflate_copy__inbounds!.loop1.post().2» =>
    have h := congrArg (List.take (op - 1 + len).toNat) prefix_eq
    rw [List.take_take, Nat.min_eq_left (by vjl_lia)] at h
    rw [h]
    conv_rhs => rw [← lzc_take _ dist (o - op).toNat len.toNat (by vjl_lia)]
    congr 1
    rw [List.length_take, Nat.min_eq_left (by vjl_lia)]; vjl_lia
  case «inflate_copy__inbounds!.loop3.inv.loop3.prefix_eq» =>
    refine copy_byte buf _ op dist k ?_ (by vjl_lia) (by vjl_lia) (by vjl_lia) low (by vjl_lia) prefix_eq
    rw [List.length_take, Nat.min_eq_left (by vjl_lia)]; vjl_lia
  case «inflate_copy__inbounds!.loop3.post().2» =>
    rw [show len = k by vjl_lia]; exact prefix_eq
  case «inflate_copy__inbounds!.loop2.inv.loop2.len_eq» =>
    rw [inflate_store__inbounds!_post, store8_len, len_eq]
  case «inflate_copy__inbounds!.loop2.inv.loop2.fits» =>
    rw [inflate_store__inbounds!_post, store8_len]; exact fits
  case «inflate_copy__inbounds!.loop2.inv.loop2.prefix_eq» =>
    rw [inflate_store__inbounds!_post, val, show o + 8 - op = (o - op) + 8 by ring, show ((o - op) + 8).toNat = (o - op).toNat + 8 by vjl_lia]
    exact copy_run buf _ o op (o - op).toNat (by rw [List.length_take, Nat.min_eq_left (by vjl_lia)]; vjl_lia) (by vjl_lia) far
      (by vjl_lia) byte0 byte1 prefix_eq
  case «inflate_copy__inbounds!.loop2.post().2» =>
    subst one
    have h := congrArg (List.take (op - 1 + len).toNat) prefix_eq
    rw [List.take_take, Nat.min_eq_left (by vjl_lia)] at h
    rw [h]
    conv_rhs => rw [← lzc_take _ 1 (o - op).toNat len.toNat (by vjl_lia)]
    congr 1
    rw [List.length_take, Nat.min_eq_left (by vjl_lia)]; vjl_lia
  all_goals
    obtain ⟨b0, b1⟩ := u8_idx buf buf_elems (op - 1) (by vjl_lia) (by vjl_lia)
    simp only [Obl]
    try rw [take_idx' _ _ _ (by vjl_lia) (by vjl_lia) le_rfl]
  all_goals try vjl_unwrap
  all_goals first
    | exact ⟨by vjl_lia, by vjl_lia⟩
    | rfl
    | vjl_lia
    | (simp only [IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, Bool.false_eq_true, if_false]
       constructor <;> vjl_lia)

end Inflate
