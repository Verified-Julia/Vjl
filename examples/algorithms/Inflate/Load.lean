import Inflate.Program

open Vjl Vjl.Logic

namespace Inflate

abbrev or64 (a b : Int) : Int := IntTy.u64.wrap (BitOp.apply .u64 .or a b)

abbrev shl64 (a c : Int) : Int := IntTy.u64.wrap (BitOp.apply .u64 .shl a c)

theorem load_bytes (buf : List Int) (hb : ∀ x ∈ buf, IntTy.u8.InRange x) (i : Int) (h1 : 1 ≤ i)
    (h2 : i + 7 ≤ buf.length) :
    or64 (or64 (or64 (or64 (or64 (or64 (or64 buf⟦i⟧ (shl64 buf⟦i + 1⟧ 8)) (shl64 buf⟦i + 2⟧ 16))
      (shl64 buf⟦i + 3⟧ 24)) (shl64 buf⟦i + 4⟧ 32)) (shl64 buf⟦i + 5⟧ 40)) (shl64 buf⟦i + 6⟧ 48))
      (shl64 buf⟦i + 7⟧ 56) = streamBits buf (8 * (i - 1)) 64 := by
  have b : ∀ k : Nat, k < 8 → buf⟦i + (k : Int)⟧ = streamBits buf (8 * (i - 1) + ((8 * k : Nat) : Int)) 8 := by
    intro k hk
    rw [idx_eq_streamBits hb (by vjl_lia) (by vjl_lia), show 8 * (i + (k : Int) - 1) = 8 * (i - 1) + ((8 * k : Nat) : Int) by
      push_cast; ring]
  have b0 := b 0 (by vjl_lia)
  simp only [Nat.cast_zero, add_zero, Nat.mul_zero] at b0
  unfold or64 shl64
  rw [b0, show buf⟦i + 1⟧ = _ from b 1 (by vjl_lia), show buf⟦i + 2⟧ = _ from b 2 (by vjl_lia),
    show buf⟦i + 3⟧ = _ from b 3 (by vjl_lia), show buf⟦i + 4⟧ = _ from b 4 (by vjl_lia),
    show buf⟦i + 5⟧ = _ from b 5 (by vjl_lia), show buf⟦i + 6⟧ = _ from b 6 (by vjl_lia),
    show buf⟦i + 7⟧ = _ from b 7 (by vjl_lia)]
  rw [show (8 : Int) = ((8 * 1 : Nat) : Int) from rfl, show (8 : Nat) = 8 * 1 from rfl,
    or_bytes _ _ 1 (by vjl_lia)]
  rw [show (16 : Int) = ((8 * 2 : Nat) : Int) from rfl, show 8 * 1 + 8 = 8 * 2 from rfl,
    or_bytes _ _ 2 (by vjl_lia)]
  rw [show (24 : Int) = ((8 * 3 : Nat) : Int) from rfl, show 8 * 2 + 8 = 8 * 3 from rfl,
    or_bytes _ _ 3 (by vjl_lia)]
  rw [show (32 : Int) = ((8 * 4 : Nat) : Int) from rfl, show 8 * 3 + 8 = 8 * 4 from rfl,
    or_bytes _ _ 4 (by vjl_lia)]
  rw [show (40 : Int) = ((8 * 5 : Nat) : Int) from rfl, show 8 * 4 + 8 = 8 * 5 from rfl,
    or_bytes _ _ 5 (by vjl_lia)]
  rw [show (48 : Int) = ((8 * 6 : Nat) : Int) from rfl, show 8 * 5 + 8 = 8 * 6 from rfl,
    or_bytes _ _ 6 (by vjl_lia)]
  rw [show (56 : Int) = ((8 * 7 : Nat) : Int) from rfl, show 8 * 6 + 8 = 8 * 7 from rfl,
    or_bytes _ _ 7 (by vjl_lia)]

theorem inflate_load.proof : inflate_load.Obligations := by
  vjl_auto2
  all_goals first
    | exact u64_of_u8 (inRange_idx buf_elems (by vjl_lia) (by vjl_lia))
    | exact load_bytes buf buf_elems i (by vjl_lia) (by vjl_lia)

theorem inflate_load__inbounds.proof : inflate_load__inbounds.Obligations := by
  vjl_auto2
  all_goals first
    | exact u64_of_u8 (inRange_idx buf_elems (by vjl_lia) (by vjl_lia))
    | exact load_bytes buf buf_elems i (by vjl_lia) (by vjl_lia)

end Inflate
