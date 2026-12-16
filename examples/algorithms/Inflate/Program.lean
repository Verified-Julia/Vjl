import Inflate.Accel
import Vjl.Proof.Logic.Verify

open Vjl Vjl.Logic

namespace Inflate

vjl_spec inflate!

vjl_spec inflate_load
  requires 1 ≤ i ∧ i + 7 ≤ buf.length
  ensures result = streamBits buf (8 * (i - 1)) 64

vjl_spec inflate_load__inbounds
  requires 1 ≤ i ∧ i + 7 ≤ buf.length
  ensures result = streamBits buf (8 * (i - 1)) 64

vjl_spec inflate_refill returns (b1, i1, c1)
  requires 0 ≤ nin ∧ nin ≤ buf.length ∧ (buf.length : Int) < 2 ^ 56 ∧ ip ≤ nin + 1024 ∧ Window (buf.take nin.toNat) bb ip cnt
  ensures Window (buf.take nin.toNat) b1 i1 c1 ∧ 56 ≤ c1 ∧ 8 * (i1 - 1) - c1 = 8 * (ip - 1) - cnt ∧ i1 ≤ ip + 7

vjl_loop inflate_refill.loop1
  invariant RefillLoop (buf.take nin.toNat) bb ip cnt b i c
  decreasing 56 - c

vjl_spec inflate_refill__inbounds returns (b1, i1, c1)
  requires 0 ≤ nin ∧ nin ≤ buf.length ∧ (buf.length : Int) < 2 ^ 56 ∧ ip ≤ nin + 1024 ∧ Window (buf.take nin.toNat) bb ip cnt
  ensures Window (buf.take nin.toNat) b1 i1 c1 ∧ 56 ≤ c1 ∧ 8 * (i1 - 1) - c1 = 8 * (ip - 1) - cnt ∧ i1 ≤ ip + 7

vjl_loop inflate_refill__inbounds.loop1
  invariant RefillLoop (buf.take nin.toNat) bb ip cnt b i c
  decreasing 56 - c

vjl_spec inflate_lbase__inbounds
  requires 0 ≤ i ∧ i ≤ 28
  ensures result = lbaseL i

vjl_spec inflate_lextra__inbounds
  requires 0 ≤ i ∧ i ≤ 28
  ensures result = lextraL i

vjl_spec inflate_dbase__inbounds
  requires 0 ≤ i ∧ i ≤ 29
  ensures result = dbaseL i

vjl_spec inflate_dextra__inbounds
  requires 0 ≤ i ∧ i ≤ 29
  ensures result = dextraL i

vjl_spec inflate_lit_entry__inbounds
  requires 0 ≤ s ∧ s < 320 ∧ 1 ≤ l ∧ l ≤ 15
  ensures result = litE s l

vjl_spec inflate_dist_entry__inbounds
  requires 0 ≤ s ∧ s < 320 ∧ 1 ≤ l ∧ l ≤ 15
  ensures result = distE s l

vjl_spec inflate_cl_entry__inbounds
  requires 0 ≤ s ∧ s < 320 ∧ 1 ≤ l ∧ l ≤ 15
  ensures result = clE s l

vjl_spec inflate_counts! modifies count apart count lens
  requires (count.length : Int) = 16 ∧ 0 ≤ n ∧ n ≤ lens.length ∧ n ≤ 320 ∧
    (∀ k, 1 ≤ k → k ≤ n → 0 ≤ lens⟦k⟧ ∧ lens⟦k⟧ ≤ 15)
  ensures (count.length : Int) = 16 ∧
    (∀ l, 0 ≤ l → l ≤ 15 → count⟦l + 1⟧ = hcount (lens.take n.toNat) l) ∧ result = hroom (lens.take n.toNat)

vjl_loop inflate_counts!.loop1
  invariant CountZero count l
  decreasing 16 - l

vjl_loop inflate_counts!.loop2
  invariant CountLoop lens n count s
  decreasing n - s

vjl_loop inflate_counts!.loop3
  invariant RoomLoop lens n count l room
  decreasing 16 - l

vjl_spec inflate_sort! modifies sorted offs distinct sorted offs count lens
  requires (offs.length : Int) = 16 ∧ (count.length : Int) = 16 ∧ 0 ≤ n ∧ n ≤ lens.length ∧
    n ≤ sorted.length ∧ n ≤ 320 ∧ (∀ k, 1 ≤ k → k ≤ n → 0 ≤ lens⟦k⟧ ∧ lens⟦k⟧ ≤ 15) ∧
    (∀ l, 0 ≤ l → l ≤ 15 → count⟦l + 1⟧ = hcount (lens.take n.toNat) l) ∧ (∀ x ∈ sorted, 0 ≤ x ∧ x < 320)
  ensures sorted.length = old_sorted.length ∧ (offs.length : Int) = 16 ∧ (∀ x ∈ sorted, 0 ≤ x ∧ x < 320) ∧
    ∀ l : Nat, 1 ≤ l → l ≤ 15 → Covers (lens.take n.toNat) l (fun j => sorted⟦startC count l + j + 1⟧)

vjl_loop inflate_sort!.loop1
  invariant OffsInit count offs l
  decreasing 15 - l

vjl_loop inflate_sort!.loop2
  invariant SortLoop lens n count sorted old_sorted offs s
  decreasing n - s

vjl_spec inflate_table! modifies tab apart tab sorted tab count
  requires (tab.length : Int) = 2 ^ tb.toNat ∧ 1 ≤ tb ∧ tb ≤ 11 ∧ (count.length : Int) = 16 ∧
    (∀ l, 0 ≤ l → l ≤ 15 → 0 ≤ count⟦l + 1⟧ ∧ count⟦l + 1⟧ ≤ 320) ∧ startC count 16 ≤ sorted.length ∧
    (sorted.length : Int) ≤ 320 ∧ (∀ x ∈ sorted, 0 ≤ x ∧ x < 320) ∧ 0 ≤ kind ∧ kind ≤ 2
  ensures tab.length = old_tab.length ∧
    ∀ t : Nat, (t : Int) < 2 ^ tb.toNat → tab⟦(t : Int) + 1⟧ = tabE kind (idec count sorted t 1 tb.toNat)

vjl_loop inflate_table!.loop1
  invariant TabZero tab size j tb
  decreasing size - j

vjl_loop inflate_table!.loop2
  invariant TabOuter count sorted tab kind tb size code idx l
  decreasing tb + 1 - l, 3

vjl_loop inflate_table!.loop3
  invariant TabMid count sorted tab kind tb size code idx l c
  decreasing tb + 1 - l, 2, c

vjl_loop inflate_table!.loop4
  invariant Reverse count sorted tab kind tb size code idx l c e r k
  decreasing tb + 1 - l, 2, c, 1, l - k

vjl_loop inflate_table!.loop5
  invariant TabFill count sorted tab kind tb size code idx l c e j
  decreasing tb + 1 - l, 2, c, 0, size - j

vjl_spec inflate_slow__inbounds returns (s, l)
  requires (count.length : Int) = 16 ∧ (∀ l, 0 ≤ l → l ≤ 15 → 0 ≤ count⟦l + 1⟧ ∧ count⟦l + 1⟧ ≤ 320) ∧
    startC count 16 ≤ sorted.length ∧ (sorted.length : Int) ≤ 320
  ensures (s, l) = idec count sorted bb.toNat 1 15

vjl_loop inflate_slow__inbounds.loop1
  invariant SlowLoop count bb code first idx l
  decreasing 16 - l

vjl_spec inflate_usable
  requires 0 ≤ n ∧ n ≤ lens.length ∧ room = hroom (lens.take n.toNat)
  ensures result = decide (Specs.huff_usable (lens.take n.toNat))

vjl_loop inflate_usable.loop1
  invariant UsableLoop lens n room s
  decreasing n - s

vjl_spec inflate_store__inbounds! modifies buf
  requires 1 ≤ i ∧ i + 7 ≤ buf.length
  ensures buf = store8 old_buf i x

vjl_spec inflate_copy__inbounds! modifies buf
  requires 1 ≤ dist ∧ dist ≤ op - 1 ∧ 0 ≤ len ∧ op + len - 1 ≤ buf.length ∧ (buf.length : Int) < 2 ^ 56
  ensures buf.length = old_buf.length ∧ buf.take (op - 1 + len).toNat = lzc (old_buf.take (op - 1).toNat) dist len.toNat

vjl_loop inflate_copy__inbounds!.loop1
  invariant CopyWords buf old_buf op dist len src stop o
  decreasing stop + 8 - o

vjl_loop inflate_copy__inbounds!.loop2
  invariant CopyRun buf old_buf op dist len v stop o
  decreasing stop + 8 - o

vjl_loop inflate_copy__inbounds!.loop3
  invariant CopyBytes buf old_buf op dist len k
  decreasing len - k

vjl_spec inflate_copy_u__inbounds! modifies buf
  requires 1 ≤ dist ∧ dist ≤ op - 1 ∧ 0 ≤ len ∧ op + len + 15 ≤ buf.length ∧ (buf.length : Int) < 2 ^ 56
  ensures buf.length = old_buf.length ∧ buf.take (op - 1 + len).toNat = lzc (old_buf.take (op - 1).toNat) dist len.toNat

vjl_loop inflate_copy_u__inbounds!.loop1
  invariant CopyWide buf old_buf op dist len (stop - 8) (o - 8)
  decreasing stop + 16 - o

vjl_loop inflate_copy_u__inbounds!.loop2
  invariant CopyRun buf old_buf op dist len v stop o
  decreasing stop + 8 - o

vjl_loop inflate_copy_u__inbounds!.loop3
  invariant CopyStride buf old_buf op dist len v stop o
  decreasing stop + 8 - o

vjl_spec inflate_litsym__inbounds
  requires SymTabs littab litsorted litcount 0 11
  ensures result = tabE 0 (idec litcount litsorted bb.toNat 1 15)

vjl_spec inflate_distsym__inbounds
  requires SymTabs distab distsorted distcount 1 8
  ensures result = tabE 1 (idec distcount distsorted bb.toNat 1 15)

vjl_spec inflate_lendist__inbounds returns (b3, used, len, dist, st)
  requires 0 ≤ e ∧ e < 4294967296 ∧ ldX e ≤ 5 ∧ SymTabs distab distsorted distcount 1 8
  ensures len = ldLen bb e ∧ (st = 0 ∨ st = -1) ∧
    (st = 0 ↔ ((ldR distcount distsorted bb e).2 ≠ 0 ∧ (ldR distcount distsorted bb e).1 < 30)) ∧
    (st = 0 → used = ldUsed distcount distsorted bb e ∧
      dist = ldDist distcount distsorted bb e ∧
      b3 = ((bb.toNat / 2 ^ (ldUsed distcount distsorted bb e).toNat : Nat) : Int)) ∧
    (st ≠ 0 → 0 ≤ used ∧ used ≤ 20 ∧ 0 ≤ b3 ∧ b3 < 2 ^ 64)

vjl_spec inflate_clens! returns (b2, i2, c2) modifies cllens apart cllens buf
  requires 0 ≤ nin ∧ nin ≤ buf.length ∧ (buf.length : Int) < 2 ^ 56 ∧ ip0 ≤ nin + 128 ∧
    Window (buf.take nin.toNat) bb0 ip0 cnt0 ∧ (cllens.length : Int) = 19 ∧ 4 ≤ ncode ∧ ncode ≤ 19
  ensures (cllens.length : Int) = 19 ∧ Window (buf.take nin.toNat) b2 i2 c2 ∧
    8 * (i2 - 1) - c2 = 8 * (ip0 - 1) - cnt0 + 3 * ncode ∧ i2 ≤ ip0 + 133 ∧
    (∀ k, 0 ≤ k → k ≤ 18 → cllens⟦k + 1⟧ = clsum (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0) ncode.toNat k) ∧
    (∀ k, 1 ≤ k → k ≤ 19 → 0 ≤ cllens⟦k⟧ ∧ cllens⟦k⟧ ≤ 7)

vjl_loop inflate_clens!.loop1
  invariant ClZero cllens j
  decreasing 19 - j

vjl_loop inflate_clens!.loop2
  invariant ClLoop buf nin cllens bb ip cnt ip0 cnt0 j ncode
  decreasing ncode - j

vjl_spec inflate_lens! returns (b3, i3, c3, st) modifies lens distinct lens buf cltab clsorted clcount
  requires 0 ≤ nin ∧ nin ≤ buf.length ∧ (buf.length : Int) < 2 ^ 56 ∧ ip0 ≤ nin + 300 ∧
    0 ≤ 8 * (ip0 - 1) - cnt0 ∧ Window (buf.take nin.toNat) bb0 ip0 cnt0 ∧ 1 ≤ m ∧ m ≤ lens.length ∧ m ≤ 316 ∧
    SymTabs cltab clsorted clcount 2 7 ∧ (∀ l, 8 ≤ l → l ≤ 15 → clcount⟦l + 1⟧ = 0)
  ensures lens.length = old_lens.length ∧ (st = 0 ∨ st = -1) ∧
    (st = 0 →
      Window (buf.take nin.toNat) b3 i3 c3 ∧ i3 ≤ nin + 9 ∧
      8 * (ip0 - 1) - cnt0 ≤ 8 * (i3 - 1) - c3 ∧
      (∀ k, 0 ≤ k → k < m → 0 ≤ lens⟦k + 1⟧ ∧ lens⟦k + 1⟧ ≤ 15) ∧
      ∀ CL, Canon CL clcount clsorted →
        (8 * (i3 - 1) - c3 ≤ 8 * nin →
          cle (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0) CL 0 (-1) m = 8 * (i3 - 1) - c3 ∧
          ∀ k, 0 ≤ k → k < m → lens⟦k + 1⟧ = clv (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0) CL 0 (-1) m k) ∧
        (8 * nin < 8 * (i3 - 1) - c3 →
          cle (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0) CL 0 (-1) m = -1)) ∧
    (st ≠ 0 → ∀ CL, Canon CL clcount clsorted →
      cle (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0) CL 0 (-1) m = -1)

vjl_loop inflate_lens!.loop1
  invariant LensLoop buf old_lens lens nin ip0 cnt0 m clsorted clcount bb ip cnt i prev
  decreasing m - i

vjl_loop inflate_lens!.loop2
  invariant RepLoop buf old_lens lens nin ip0 cnt0 m clsorted clcount bb ip cnt i v r k
  decreasing m - i, r - k

vjl_spec inflate_dynamic! returns (b1, i1, c1, nl, nd, dst) modifies lens apart buf lens
  requires 0 ≤ nin ∧ nin ≤ buf.length ∧ (buf.length : Int) < 2 ^ 56 ∧ ip0 ≤ nin + 64 ∧
    3 ≤ 8 * (ip0 - 1) - cnt0 ∧ Window (buf.take nin.toNat) bb0 ip0 cnt0 ∧ (lens.length : Int) = 320
  ensures (lens.length : Int) = 320 ∧ (dst = 0 ∨ dst = -1) ∧
    (dst = 0 →
      Window (buf.take nin.toNat) b1 i1 c1 ∧ i1 ≤ nin + 9 ∧
      8 * (i1 - 1) - c1 ≤ 8 * nin ∧ 8 * (ip0 - 1) - cnt0 ≤ 8 * (i1 - 1) - c1 ∧
      nl = snlen (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3) ∧
      nd = sndist (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3) ∧ sizesok (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3) ∧ clok (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3) ∧ lensok (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3) ∧
      sdynend (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3) = 8 * (i1 - 1) - c1 ∧
      ∀ k, 0 ≤ k → k < snlen (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3) + sndist (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3) →
        lens⟦k + 1⟧ = sdynlen (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3) k ∧ 0 ≤ lens⟦k + 1⟧ ∧ lens⟦k + 1⟧ ≤ 15) ∧
    (dst ≠ 0 → ¬(sizesok (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3) ∧ clok (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3) ∧ lensok (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3)))

vjl_spec inflate_fixed_lens! modifies litlens distlens apart litlens distlens
  requires (litlens.length : Int) = 288 ∧ (distlens.length : Int) = 32
  ensures (litlens.length : Int) = 288 ∧ (distlens.length : Int) = 32 ∧
    (∀ k, 0 ≤ k → k < 288 → litlens⟦k + 1⟧ = fixL k) ∧ (∀ k, 0 ≤ k → k < 30 → distlens⟦k + 1⟧ = 5)

vjl_loop inflate_fixed_lens!.loop1
  invariant FixLoop1 litlens distlens s
  decreasing 288 - s

vjl_loop inflate_fixed_lens!.loop2
  invariant FixLoop2 litlens distlens s
  decreasing 30 - s

vjl_spec inflate_copy_lens! modifies litlens distlens distinct litlens distlens lens
  requires (litlens.length : Int) = 288 ∧ (distlens.length : Int) = 32 ∧ (lens.length : Int) = 320 ∧ 0 ≤ nlit ∧
    nlit ≤ 288 ∧ 0 ≤ ndist ∧ ndist ≤ 30
  ensures (litlens.length : Int) = 288 ∧ (distlens.length : Int) = 32 ∧
    (∀ k, 0 ≤ k → k < nlit → litlens⟦k + 1⟧ = lens⟦k + 1⟧) ∧ (∀ k, 0 ≤ k → k < ndist → distlens⟦k + 1⟧ = lens⟦nlit + k + 1⟧)

vjl_loop inflate_copy_lens!.loop1
  invariant CopyLoop1 litlens distlens lens nlit s
  decreasing nlit - s

vjl_loop inflate_copy_lens!.loop2
  invariant CopyLoop2 litlens distlens lens nlit ndist s
  decreasing ndist - s

vjl_spec inflate_code! modifies tab sorted count offs distinct tab sorted count offs lens
  requires (tab.length : Int) = 2 ^ tb.toNat ∧ 1 ≤ tb ∧ tb ≤ 11 ∧ (count.length : Int) = 16 ∧
    (offs.length : Int) = 16 ∧ 0 ≤ n ∧ n ≤ lens.length ∧ n ≤ sorted.length ∧ n ≤ 288 ∧ (sorted.length : Int) ≤ 320 ∧
    (∀ k, 1 ≤ k → k ≤ n → 0 ≤ lens⟦k⟧ ∧ lens⟦k⟧ ≤ 15) ∧ (∀ x ∈ sorted, 0 ≤ x ∧ x < 320) ∧ 0 ≤ kind ∧ kind ≤ 2
  ensures tab.length = old_tab.length ∧ sorted.length = old_sorted.length ∧ (count.length : Int) = 16 ∧
    (offs.length : Int) = 16 ∧ (∀ x ∈ sorted, 0 ≤ x ∧ x < 320) ∧ (result = 0 ∨ result = -1) ∧
    (result = 0 → SymTabs tab sorted count kind tb.toNat ∧ Canon (lens.take n.toNat) count sorted) ∧
    (dyn = false → result = 0) ∧
    (dyn = true → (result = 0 ↔ Specs.huff_usable (lens.take n.toNat)))

vjl_spec inflate_stored! returns (ip1, op1, sst) modifies buf
  requires 0 ≤ nin ∧ nin ≤ buf.length ∧ (buf.length : Int) < 2 ^ 56 ∧ 0 ≤ cnt0 ∧ cnt0 < 64 ∧ 1 ≤ ip0 ∧
    ip0 ≤ nin + 16 ∧ 3 ≤ 8 * (ip0 - 1) - cnt0 ∧ nin + 1 ≤ op0 ∧ op0 ≤ buf.length + 1
  ensures buf.length = old_buf.length ∧ buf.take nin.toNat = old_buf.take nin.toNat ∧
    (sst = 0 ∨ sst = -1) ∧
    (sst = 0 → (sstoredAt (old_buf.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3)).2.2.1 = 3 ∧ 8 * (ip1 - 1) = (sstoredAt (old_buf.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3)).1 ∧
      op1 = op0 + (sstoredAt (old_buf.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3)).2.2.2.1 ∧ op1 ≤ buf.length + 1 ∧ ip1 ≤ nin + 1 ∧
      (8 * (ip0 - 1) - cnt0) + 32 ≤ 8 * (ip1 - 1) ∧
      outOf buf nin op1 = outOf old_buf nin op0 ++ storedOut (old_buf.take nin.toNat) (sstoredAt (old_buf.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3)).2.2.2.2 (sstoredAt (old_buf.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3)).2.2.2.1) ∧
    (sst ≠ 0 → (8 * (ip0 - 1) - cnt0) ≤ 8 * nin →
      (sstoredAt (old_buf.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3)).2.2.1 = -1 ∨ ((sstoredAt (old_buf.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3)).2.2.1 = 3 ∧ (buf.length : Int) < op0 + (sstoredAt (old_buf.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3)).2.2.2.1 - 1))

vjl_loop inflate_stored!.loop1
  invariant StoredLoop buf old_buf nin ip0 cnt0 ip op0 len k
  decreasing len - k

vjl_spec inflate_dprep! modifies dd ee distinct dd ee distab
  requires (dd.length : Int) = 256 ∧ (ee.length : Int) = 256 ∧ (distab.length : Int) = 256
  ensures dd.length = old_dd.length ∧ ee.length = old_ee.length ∧ DPrep dd ee distab

vjl_loop inflate_dprep!.loop1
  invariant DPrepLoop dd ee distab k
  decreasing 256 - k

vjl_spec inflate_fconst__inbounds returns (x, islen, cf, lenf, lim, add, mask)
  requires 1 ≤ l ∧ l ≤ 15 ∧ e % 32 = l
  ensures x = e / 1024 % 32 ∧ islen = decide (e / 256 % 4 = 1) ∧
    cf = (if e / 256 % 256 = 0 then fLit e else e % 32 + 32768) ∧ lenf = fLen e ∧
    lim = 11 - l - e / 1024 % 32 ∧
    add = e / 65536 * 33554432 + (l + e / 1024 % 32) * 257 ∧
    mask = 2 ^ (e / 1024 % 32).toNat - 1

vjl_spec inflate_fval__inbounds
  requires 0 ≤ i ∧ i < 2048 ∧ 0 ≤ x ∧ x < 32 ∧ mask = 2 ^ x.toNat - 1 ∧ DPrepB dd ee ∧ add < 2 ^ 42
  ensures result = (if islen = true then
      (if ee⟦i / 2 ^ x.toNat % 256 + 1⟧ ≤ lim then dd⟦i / 2 ^ x.toNat % 256 + 1⟧ + add + i % 2 ^ x.toNat * 33554432
       else lenf)
    else cf)

vjl_spec inflate_littab! modifies tab fast distinct tab fast sorted count dd ee
  requires (tab.length : Int) = 2 ^ tb.toNat ∧ tb = 11 ∧ kind = 0 ∧ (fast.length : Int) = 2048 ∧
    (count.length : Int) = 16 ∧ (∀ l, 0 ≤ l → l ≤ 15 → 0 ≤ count⟦l + 1⟧ ∧ count⟦l + 1⟧ ≤ 320) ∧
    startC count 16 ≤ sorted.length ∧ (sorted.length : Int) ≤ 320 ∧ (∀ x ∈ sorted, 0 ≤ x ∧ x < 320) ∧
    DPrepB dd ee
  ensures tab.length = old_tab.length ∧ fast.length = old_fast.length ∧
    (∀ t : Nat, (t : Int) < 2 ^ tb.toNat → tab⟦(t : Int) + 1⟧ = tabE kind (idec count sorted t 1 tb.toNat)) ∧
    ∀ t : Nat, t < 2048 → fast⟦(t : Int) + 1⟧ = fuseD tab dd ee t

vjl_loop inflate_littab!.loop1
  invariant LtZero tab fast size j tb
  decreasing size - j

vjl_loop inflate_littab!.loop2
  invariant WithFast (TabOuter count sorted tab kind tb size code idx l) tab fast dd ee
  decreasing tb + 1 - l, 3

vjl_loop inflate_littab!.loop3
  invariant WithFast (TabMid count sorted tab kind tb size code idx l c) tab fast dd ee
  decreasing tb + 1 - l, 2, c

vjl_loop inflate_littab!.loop4
  invariant WithFast (Reverse count sorted tab kind tb size code idx l c e r k) tab fast dd ee
  decreasing tb + 1 - l, 2, c, 1, l - k

vjl_loop inflate_littab!.loop5
  invariant LtFill count sorted tab fast dd ee kind tb size code idx l c e j i
  decreasing tb + 1 - l, 2, c, 0, size - j

vjl_spec inflate_litcode! modifies tab fast sorted count offs distinct tab fast sorted count offs lens distab
  requires (tab.length : Int) = 2048 ∧ (fast.length : Int) = 2048 ∧ (distab.length : Int) = 256 ∧
    (count.length : Int) = 16 ∧ (offs.length : Int) = 16 ∧ 0 ≤ n ∧ n ≤ lens.length ∧ n ≤ sorted.length ∧ n ≤ 288 ∧
    (sorted.length : Int) ≤ 320 ∧ (∀ k, 1 ≤ k → k ≤ n → 0 ≤ lens⟦k⟧ ∧ lens⟦k⟧ ≤ 15) ∧ (∀ x ∈ sorted, 0 ≤ x ∧ x < 320)
  ensures tab.length = old_tab.length ∧ fast.length = old_fast.length ∧ sorted.length = old_sorted.length ∧
    (count.length : Int) = 16 ∧ (offs.length : Int) = 16 ∧ (∀ x ∈ sorted, 0 ≤ x ∧ x < 320) ∧ (result = 0 ∨ result = -1) ∧
    (result = 0 → SymTabs tab sorted count 0 (Int.toNat 11) ∧ Canon (lens.take n.toNat) count sorted ∧
      ∀ t : Nat, t < 2048 → fast⟦(t : Int) + 1⟧ = fuseU tab distab t) ∧
    (dyn = false → result = 0) ∧
    (dyn = true → (result = 0 ↔ Specs.huff_usable (lens.take n.toNat)))

vjl_spec inflate_tables! returns (bb1, ip1, cnt1, tst) modifies littab distab litsorted litcount distsorted distcount fast
  distinct buf littab distab litsorted litcount distsorted distcount fast
  requires 0 ≤ nin ∧ nin ≤ buf.length ∧ (buf.length : Int) < 2 ^ 56 ∧ ip0 ≤ nin + 64 ∧
    3 ≤ 8 * (ip0 - 1) - cnt0 ∧ Window (buf.take nin.toNat) bb0 ip0 cnt0 ∧ (kind = 1 ∨ kind = 2) ∧ kind = bits (buf.take nin.toNat) ((8 * (ip0 - 1) - cnt0 - 3) + 1) 2 ∧
    Arrs6 littab distab litsorted litcount distsorted distcount ∧ (fast.length : Int) = 2048
  ensures Arrs6 littab distab litsorted litcount distsorted distcount ∧ fast.length = old_fast.length ∧
    (tst = 0 ∨ tst = -1) ∧
    (tst ≠ 0 → kind = 2 ∧ ¬Specs.inflate_dyn_ok (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3)) ∧
    (tst = 0 → Window (buf.take nin.toNat) bb1 ip1 cnt1 ∧ ip1 ≤ nin + 64 ∧
      BlockTabs (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3) littab distab litsorted litcount distsorted distcount ∧
      (∀ t : Nat, t < 2048 → fast⟦(t : Int) + 1⟧ = fuseU littab distab t) ∧
      (kind = 1 → (8 * (ip1 - 1) - cnt1) = 8 * (ip0 - 1) - cnt0) ∧
      (kind = 2 → Specs.inflate_dyn_ok (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3) ∧ sdynend (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0 - 3) = (8 * (ip1 - 1) - cnt1) ∧ (8 * (ip1 - 1) - cnt1) ≤ 8 * nin ∧
        8 * (ip0 - 1) - cnt0 ≤ (8 * (ip1 - 1) - cnt1)))

vjl_spec inflate_block! returns (bb', ip', cnt', op', st) modifies buf distinct buf littab distab litsorted litcount distsorted distcount
  requires 0 ≤ nin ∧ nin + 1 ≤ op0 ∧ op0 ≤ buf.length + 1 ∧ (buf.length : Int) < 2 ^ 56 ∧
    ip0 ≤ nin + 64 ∧ 0 ≤ 8 * (ip0 - 1) - cnt0 ∧ Window (buf.take nin.toNat) bb0 ip0 cnt0 ∧
    BlockTabs (buf.take nin.toNat) hdr littab distab litsorted litcount distsorted distcount
  ensures buf.length = old_buf.length ∧ buf.take nin.toNat = old_buf.take nin.toNat ∧
    (st = 0 ∨ st = -1) ∧
    (st = 0 →
      Window (old_buf.take nin.toNat) bb' ip' cnt' ∧ ip' ≤ nin + 9 ∧
      nin + 1 ≤ op' ∧ op' ≤ buf.length + 1 ∧
      Rel (old_buf.take nin.toNat) nin (8 * (ip0 - 1) - cnt0) hdr (outOf old_buf nin op0)
        (8 * (ip' - 1) - cnt') (eobNext (old_buf.take nin.toNat) hdr) (outOf buf nin op')) ∧
    (st ≠ 0 →
      Fails (old_buf.take nin.toNat) nin (buf.length - nin) (8 * (ip0 - 1) - cnt0) hdr (outOf old_buf nin op0))

vjl_loop inflate_block!.loop1
  invariant BlockLoop buf old_buf nin ip0 cnt0 op0 bb ip cnt op hdr lim
  decreasing 8 * nin + 200 - (8 * (ip - 1) - cnt)

vjl_spec inflate_step! returns (bb', cnt', op', st) modifies buf distinct buf littab distab litsorted litcount distsorted distcount
  requires 0 ≤ nin ∧ nin + 1 ≤ op0 ∧ op0 + 300 ≤ buf.length ∧ (buf.length : Int) < 2 ^ 56 ∧
    ip0 ≤ nin + 64 ∧ 0 ≤ 8 * (ip0 - 1) - cnt0 ∧ 56 ≤ cnt0 ∧ Window (buf.take nin.toNat) bb0 ip0 cnt0 ∧
    BlockTabs (buf.take nin.toNat) hdr littab distab litsorted litcount distsorted distcount
  ensures (st = 0 ∨ st = 1 ∨ st = -1) ∧
    (st = 0 → BlockLoop buf old_buf nin ip0 cnt0 op0 bb' ip0 cnt' op' hdr buf.length ∧
      cnt' < cnt0 ∧ op' ≤ op0 + 290) ∧
    (st = 1 → buf = old_buf ∧ op' = op0 ∧ Window (old_buf.take nin.toNat) bb' ip0 cnt' ∧
      Rel (old_buf.take nin.toNat) nin (8 * (ip0 - 1) - cnt0) hdr (outOf old_buf nin op0)
        (8 * (ip0 - 1) - cnt') (eobNext (old_buf.take nin.toNat) hdr) (outOf old_buf nin op0)) ∧
    (st = -1 → buf.length = old_buf.length ∧ buf.take nin.toNat = old_buf.take nin.toNat ∧
      Fails (old_buf.take nin.toNat) nin (buf.length - nin) (8 * (ip0 - 1) - cnt0) hdr (outOf old_buf nin op0))

vjl_spec inflate_uent! returns (bb', cnt', op', e', st) modifies buf distinct buf fast littab distab litsorted litcount distsorted distcount
  requires 0 ≤ nin ∧ nin + 1025 ≤ op0 ∧ op0 + 320 ≤ buf.length ∧ (buf.length : Int) < 2 ^ 56 ∧
    ip ≤ nin + 64 ∧ 0 ≤ 8 * (ip - 1) - cnt0 ∧ 34 ≤ cnt0 ∧ Window (buf.take nin.toNat) bb0 ip cnt0 ∧
    BlockTabs (buf.take nin.toNat) hdr littab distab litsorted litcount distsorted distcount ∧
    (fast.length : Int) = 2048 ∧ e0 = fuseU littab distab ((bb0.toNat % 2048 : Nat) : Int) ∧ e0 / 32768 % 2 = 0
  ensures (st = 0 ∨ st = -1) ∧
    (st = 0 → BlockLoop buf old_buf nin ip cnt0 op0 bb' ip cnt' op' hdr buf.length ∧
      cnt0 - 22 ≤ cnt' ∧ cnt' < cnt0 ∧ op0 ≤ op' ∧ op' ≤ op0 + 290 ∧
      e' = fast⟦((bb'.toNat % 2048 : Nat) : Int) + 1⟧) ∧
    (st = -1 → buf.length = old_buf.length ∧ buf.take nin.toNat = old_buf.take nin.toNat ∧
      Fails (old_buf.take nin.toNat) nin (buf.length - nin) (8 * (ip - 1) - cnt0) hdr (outOf old_buf nin op0))

vjl_spec inflate_lent! returns (bb', cnt', op', e', st) modifies buf distinct buf fast littab distab litsorted litcount distsorted distcount
  requires 0 ≤ nin ∧ nin + 1025 ≤ op0 ∧ op0 + 320 ≤ buf.length ∧ (buf.length : Int) < 2 ^ 56 ∧
    ip ≤ nin + 64 ∧ 0 ≤ 8 * (ip - 1) - cnt0 ∧ 56 ≤ cnt0 ∧ Window (buf.take nin.toNat) bb0 ip cnt0 ∧
    BlockTabs (buf.take nin.toNat) hdr littab distab litsorted litcount distsorted distcount ∧
    (fast.length : Int) = 2048 ∧ e0 = fuseU littab distab ((bb0.toNat % 2048 : Nat) : Int) ∧
    e0 / 32768 % 2 = 1 ∧ e0 / 16384 % 2 = 1
  ensures (st = 0 ∨ st = 1 ∨ st = -1) ∧
    (st = 1 → buf = old_buf ∧ bb' = bb0 ∧ cnt' = cnt0 ∧ op' = op0) ∧
    (st = 0 → BlockLoop buf old_buf nin ip cnt0 op0 bb' ip cnt' op' hdr buf.length ∧
      cnt0 - 37 ≤ cnt' ∧ cnt' < cnt0 ∧ op0 ≤ op' ∧ op' ≤ op0 + 290 ∧
      e' = fast⟦((bb'.toNat % 2048 : Nat) : Int) + 1⟧) ∧
    (st = -1 → buf.length = old_buf.length ∧ buf.take nin.toNat = old_buf.take nin.toNat ∧
      Fails (old_buf.take nin.toNat) nin (buf.length - nin) (8 * (ip - 1) - cnt0) hdr (outOf old_buf nin op0))

vjl_spec inflate_run! returns (bb', ip', cnt', op', st) modifies buf distinct buf fast littab distab litsorted litcount distsorted distcount
  requires 0 ≤ nin ∧ nin + 1025 ≤ op0 ∧ op0 + 640 ≤ buf.length ∧ (buf.length : Int) < 2 ^ 56 ∧
    ip0 + 48 ≤ nin ∧ 0 ≤ 8 * (ip0 - 1) - cnt0 ∧ Window (buf.take nin.toNat) bb0 ip0 cnt0 ∧
    BlockTabs (buf.take nin.toNat) hdr littab distab litsorted litcount distsorted distcount ∧
    (fast.length : Int) = 2048 ∧ (∀ t : Nat, t < 2048 → fast⟦(t : Int) + 1⟧ = fuseU littab distab t)
  ensures (st = 0 ∨ st = 1 ∨ st = -1) ∧
    (st ≠ -1 →
      BlockLoop buf old_buf nin ip0 cnt0 op0 bb' ip' cnt' op' hdr buf.length) ∧
    (st = 0 → 56 ≤ cnt' ∧ op' + 640 ≤ buf.length ∧ ip' ≤ nin - 41) ∧
    (st = -1 → buf.length = old_buf.length ∧ buf.take nin.toNat = old_buf.take nin.toNat ∧
      Fails (old_buf.take nin.toNat) nin (buf.length - nin) (8 * (ip0 - 1) - cnt0) hdr (outOf old_buf nin op0))

vjl_loop inflate_run!.loop1
  invariant RunLoop buf old_buf nin ip0 cnt0 op0 bb ip cnt op hdr e ilim olim fast
  decreasing 8 * nin + 600 - (8 * (ip - 1) - cnt)

vjl_spec inflate_fast! returns (bb2, ip2, cnt2, op2, kst) modifies buf distinct buf fast littab distab litsorted litcount distsorted distcount
  requires 0 ≤ nin ∧ nin + 1 ≤ op0 ∧ op0 ≤ buf.length + 1 ∧ (buf.length : Int) < 2 ^ 56 ∧
    ip0 ≤ nin + 64 ∧ 0 ≤ 8 * (ip0 - 1) - cnt0 ∧ Window (buf.take nin.toNat) bb0 ip0 cnt0 ∧
    BlockTabs (buf.take nin.toNat) hdr littab distab litsorted litcount distsorted distcount ∧
    (fast.length : Int) = 2048 ∧ (∀ t : Nat, t < 2048 → fast⟦(t : Int) + 1⟧ = fuseU littab distab t)
  ensures buf.length = old_buf.length ∧ buf.take nin.toNat = old_buf.take nin.toNat ∧
    (kst = 0 ∨ kst = -1) ∧
    (kst = 0 →
      Window (old_buf.take nin.toNat) bb2 ip2 cnt2 ∧ ip2 ≤ nin + 9 ∧
      nin + 1 ≤ op2 ∧ op2 ≤ buf.length + 1 ∧
      Rel (old_buf.take nin.toNat) nin (8 * (ip0 - 1) - cnt0) hdr (outOf old_buf nin op0)
        (8 * (ip2 - 1) - cnt2) (eobNext (old_buf.take nin.toNat) hdr) (outOf buf nin op2)) ∧
    (kst ≠ 0 →
      Fails (old_buf.take nin.toNat) nin (buf.length - nin) (8 * (ip0 - 1) - cnt0) hdr (outOf old_buf nin op0))

vjl_loop inflate_fast!.loop1
  invariant BlockLoop buf old_buf nin ip0 cnt0 op0 bb ip cnt op hdr buf.length
  decreasing 8 * nin + 600 - (8 * (ip - 1) - cnt)

vjl_loop inflate!.loop1 fresh littab distab litsorted litcount distsorted distcount fast
  distinct littab distab litsorted litcount distsorted distcount fast
  invariant MainLoop buf old_buf nin bb ip cnt op final littab distab litsorted litcount distsorted distcount ∧ (fast.length : Int) = 2048
  decreasing 8 * nin + 100 - (8 * (ip - 1) - cnt)

vjl_program

end Inflate
