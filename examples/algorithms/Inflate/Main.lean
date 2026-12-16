import Inflate.DynSem

open Vjl

namespace Inflate

def fixL (k : Int) : Int := if k < 144 then 8 else if k < 256 then 9 else if k < 280 then 7 else 8

structure FixLoop1 (litlens distlens : List Int) (s : Int) : Prop where
  len : (litlens.length : Int) = 288
  dlen : (distlens.length : Int) = 32
  low : 0 ≤ s
  high : s ≤ 288
  vals : ∀ k, 0 ≤ k → k < s → litlens⟦k + 1⟧ = fixL k

structure FixLoop2 (litlens distlens : List Int) (s : Int) : Prop where
  lit : FixLoop1 litlens distlens 288
  len : (distlens.length : Int) = 32
  low : 0 ≤ s
  high : s ≤ 30
  dvals : ∀ k, 0 ≤ k → k < s → distlens⟦k + 1⟧ = 5

structure CopyLoop1 (litlens distlens lens : List Int) (nlit s : Int) : Prop where
  len : (litlens.length : Int) = 288
  dlen : (distlens.length : Int) = 32
  low : 0 ≤ s
  high : s ≤ nlit
  vals : ∀ k, 0 ≤ k → k < s → litlens⟦k + 1⟧ = lens⟦k + 1⟧

structure CopyLoop2 (litlens distlens lens : List Int) (nlit ndist s : Int) : Prop where
  lit : CopyLoop1 litlens distlens lens nlit nlit
  len : (distlens.length : Int) = 32
  low : 0 ≤ s
  high : s ≤ ndist
  dvals : ∀ k, 0 ≤ k → k < s → distlens⟦k + 1⟧ = lens⟦nlit + k + 1⟧

theorem mk_symtabs (L tab sorted count : List Int) (kind tbI : Int)
    (hlen : (tab.length : Int) = 2 ^ tbI.toNat)
    (heq : ∀ t : Nat, (t : Int) < 2 ^ tbI.toNat → tab⟦(t : Int) + 1⟧ = tabE kind (idec count sorted t 1 tbI.toNat))
    (hcl : (count.length : Int) = 16) (hc : ∀ l, 0 ≤ l → l ≤ 15 → count⟦l + 1⟧ = hcount L l)
    (hL : (L.length : Int) ≤ sorted.length) (hLs : (L.length : Int) ≤ 320) (hS : (sorted.length : Int) ≤ 320)
    (hsym : ∀ x ∈ sorted, 0 ≤ x ∧ x < 320) : SymTabs tab sorted count kind tbI.toNat := by
  refine ⟨by rw [hlen], fun t ht => heq t (by exact_mod_cast ht), hcl, fun l h1 h2 => ?_, ?_, hS, hsym⟩
  · rw [hc l h1 h2]; have := hcount_le L l; constructor <;> lia
  · have := startC_le_len L count hc; lia

abbrev sstored (d : List Int) (p s : Int) : Int × Int × Int × Int × Int := Specs.inflate_stored d p s

abbrev salign (q : Int) : Int := Specs.inflate_align q

abbrev sstoredAt (d : List Int) (p : Int) : Int × Int × Int × Int × Int := sstored d p (salign (p + 3))

abbrev sbyte (d : List Int) (i : Int) : Int := Specs.inflate_byte d i

def storedOut (d : List Int) (b k : Int) : List Int := (irange 0 (k - 1)).map (fun j => sbyte d (b + j))

structure StoredLoop (buf old : List Int) (nin ip0 cnt0 ip op0 len k : Int) : Prop where
  st1 : (sstoredAt (old.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3)).2.2.1 = 3
  st2 : (sstoredAt (old.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3)).1 =
    8 * (ip + len - 1)
  st3 : (sstoredAt (old.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3)).2.2.2.1 = len
  st4 : (sstoredAt (old.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3)).2.2.2.2 = ip
  len_eq : buf.length = old.length
  input : buf.take nin.toNat = old.take nin.toNat
  nin0 : 0 ≤ nin
  ninl : nin ≤ old.length
  low : 0 ≤ k
  high : k ≤ len
  ip1 : 1 ≤ ip
  ipn : ip + len - 1 ≤ nin
  opl : nin + 1 ≤ op0
  oph : op0 + len - 1 ≤ old.length
  bl : (old.length : Int) < 2 ^ 56
  adv : 8 * (ip0 - 1) - cnt0 + 32 ≤ 8 * (ip - 1)
  out : outOf buf nin (op0 + k) = outOf old nin op0 ++ storedOut (old.take nin.toNat) ip k

end Inflate
