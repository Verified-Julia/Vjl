import Inflate.LentP

open Vjl Vjl.Logic

namespace Inflate

theorem inv_trans {buf1 buf2 old : List Int} {nin ip0 cnt0 op0 bb1 ip1 cnt1 op1 bb2 ip2 cnt2 op2 hdr : Int}
    (h1 : BlockLoop buf1 old nin ip0 cnt0 op0 bb1 ip1 cnt1 op1 hdr buf1.length)
    (h2 : BlockLoop buf2 buf1 nin ip1 cnt1 op1 bb2 ip2 cnt2 op2 hdr buf2.length) :
    BlockLoop buf2 old nin ip0 cnt0 op0 bb2 ip2 cnt2 op2 hdr buf2.length := by
  have hr := h2.rel
  rw [h1.input] at hr
  exact ⟨h2.len.trans h1.len, rfl, h2.input.trans h1.input, by rw [← h1.input]; exact h2.window, h2.ip_le,
    h2.op_low, h2.op_high, rel_trans h1.rel hr⟩

theorem run_fail {buf old buf2 : List Int} {nin ip0 cnt0 op0 bb ip cnt op hdr : Int}
    (hinv : BlockLoop buf old nin ip0 cnt0 op0 bb ip cnt op hdr buf.length)
    (h1 : buf2.length = buf.length) (h2 : buf2.take nin.toNat = buf.take nin.toNat)
    (h3 : Fails (buf.take nin.toNat) nin (buf2.length - nin) (8 * (ip - 1) - cnt) hdr (outOf buf nin op)) :
    buf2.length = old.length ∧ buf2.take nin.toNat = old.take nin.toNat ∧
      Fails (old.take nin.toNat) nin (buf2.length - nin) (8 * (ip0 - 1) - cnt0) hdr (outOf old nin op0) := by
  rw [hinv.input] at h3
  exact ⟨h1.trans hinv.len, h2.trans hinv.input, fail_trans hinv.rel h3⟩

theorem run_pre {buf old fast littab distab litsorted litcount distsorted distcount : List Int}
    {nin ip0 cnt0 op0 bb ip cnt op hdr e : Int}
    (hinv : BlockLoop buf old nin ip0 cnt0 op0 bb ip cnt op hdr buf.length)
    (hp0 : 0 ≤ 8 * (ip0 - 1) - cnt0)
    (htabs : BlockTabs (old.take nin.toNat) hdr littab distab litsorted litcount distsorted distcount)
    (hft : ∀ t : Nat, t < 2048 → fast⟦(t : Int) + 1⟧ = fuseU littab distab t)
    (he : e = fast⟦((bb.toNat % 2048 : Nat) : Int) + 1⟧) :
    0 ≤ 8 * (ip - 1) - cnt ∧ Window (buf.take nin.toNat) bb ip cnt ∧
      BlockTabs (buf.take nin.toNat) hdr littab distab litsorted litcount distsorted distcount ∧
      e = fuseU littab distab ((bb.toNat % 2048 : Nat) : Int) := by
  refine ⟨by have := hinv.rel.mono; vjl_lia, by rw [hinv.input]; exact hinv.window, by rw [hinv.input]; exact htabs, ?_⟩
  rw [he]
  exact hft _ (Nat.mod_lt _ (by norm_num))

theorem pre_cast (bb : Int) : ((bb.toNat % 2048 : Nat) : Int) = (bb.toNat : Int) % 2048 := by
  push_cast; rfl

theorem flag15 (e : Int) (h : IntTy.u64.InRange e) :
    IntTy.u64.wrap (BitOp.apply .u64 .and (IntTy.u64.wrap (BitOp.apply .u64 .lshr e 15)) 1) = e / 32768 % 2 := by
  have hb := u64_bounds h
  rw [lshr_u64i _ _ hb.1 hb.2 (by norm_num) (by norm_num)]
  have h0 : 0 ≤ e / 2 ^ (15 : Int).toNat := Int.ediv_nonneg hb.1 (by positivity)
  have h1 : e / 2 ^ (15 : Int).toNat < 2 ^ 64 := lt_of_le_of_lt (Int.ediv_le_self _ hb.1) hb.2
  rw [and_u64i _ h0 h1 1 (by norm_num) 1 (by norm_num)]
  norm_num

theorem flag14 (e : Int) (h : IntTy.u64.InRange e) :
    IntTy.u64.wrap (BitOp.apply .u64 .and (IntTy.u64.wrap (BitOp.apply .u64 .lshr e 14)) 1) = e / 16384 % 2 := by
  have hb := u64_bounds h
  rw [lshr_u64i _ _ hb.1 hb.2 (by norm_num) (by norm_num)]
  have h0 : 0 ≤ e / 2 ^ (14 : Int).toNat := Int.ediv_nonneg hb.1 (by positivity)
  have h1 : e / 2 ^ (14 : Int).toNat < 2 ^ 64 := lt_of_le_of_lt (Int.ediv_le_self _ hb.1) hb.2
  rw [and_u64i _ h0 h1 1 (by norm_num) 1 (by norm_num)]
  norm_num

theorem mod2_one (x : Int) (h : ¬x % 2 = 0) : x % 2 = 1 := by vjl_lia

theorem fast_rng (fast : List Int) (H : ∀ x ∈ fast, IntTy.u64.InRange x) (hl : (fast.length : Int) = 2048)
    (n : Nat) : IntTy.u64.InRange fast⟦((n % 2048 : Nat) : Int) + 1⟧ :=
  inRange_idx H (by vjl_lia) (by have := Nat.mod_lt n (show 0 < 2048 by norm_num); vjl_lia)

theorem and2047_eq (y : Int) :
    IntTy.u64.wrap (BitOp.apply .u64 .and (IntTy.u64.wrap y) 2047) = IntTy.u64.wrap y % 2048 := by
  have hb := u64_bounds (IntTy.wrap_inRange .u64 y)
  rw [and_u64i _ hb.1 hb.2 11 (by norm_num) 2047 (by norm_num)]
  norm_num

theorem refill_eqs (cnt : Int) (h0 : 0 ≤ cnt) (h : cnt < 64) :
    IntTy.i64.wrap (BitOp.apply .i64 .ashr (63 - cnt) 3) = (63 - cnt) / 8 ∧
      IntTy.i64.wrap (BitOp.apply .i64 .or cnt 56) = cnt % 8 + 56 :=
  ⟨by rw [ashr_i64 _ _ (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia)]; rfl, or56_i64 _ h0 h⟩

theorem st_ok {st : Int} (h1 : st = 0 ∨ st = -1) (h2 : ¬st < 0) : st = 0 := by vjl_lia

theorem st_fail {st : Int} (h1 : st = 0 ∨ st = -1) (h2 : st < 0) : st = -1 := by vjl_lia

theorem st_ok3 {st : Int} (h1 : st = 0 ∨ st = 1 ∨ st = -1) (h2 : ¬st < 0) (h3 : ¬0 < st) : st = 0 := by vjl_lia

theorem st_fail3 {st : Int} (h1 : st = 0 ∨ st = 1 ∨ st = -1) (h2 : st < 0) : st = -1 := by vjl_lia

theorem st_one3 {st : Int} (h1 : st = 0 ∨ st = 1 ∨ st = -1) (h2 : ¬st < 0) (h3 : 0 < st) : st = 1 := by vjl_lia

theorem bb_nat {buf old : List Int} {nin ip0 cnt0 op0 bb ip cnt op hdr lim : Int}
    (hinv : BlockLoop buf old nin ip0 cnt0 op0 bb ip cnt op hdr lim) : ∃ B : Nat, bb = B := by
  obtain ⟨w, -, -, hbw⟩ := hinv.window.width
  exact ⟨_, hbw⟩

theorem run_refill_i {buf old : List Int} {nin ip0 cnt0 op0 bb ip cnt op hdr res : Int}
    (hinv : BlockLoop buf old nin ip0 cnt0 op0 bb ip cnt op hdr buf.length)
    (hn : 0 ≤ nin) (hnl : nin ≤ buf.length) (hc : 0 ≤ cnt) (hip : ip + 7 ≤ nin)
    (hres : res = streamBits buf (8 * (ip - 1)) 64) :
    BlockLoop buf old nin ip0 cnt0 op0
      (IntTy.u64.wrap (BitOp.apply .u64 .or bb
        (IntTy.u64.wrap (BitOp.apply .u64 .shl res (IntTy.u8.wrap (IntTy.i64.wrap (BitOp.apply .i64 .and cnt 63)))))))
      (ip + IntTy.i64.wrap (BitOp.apply .i64 .ashr (63 - cnt) 3))
      (IntTy.i64.wrap (BitOp.apply .i64 .or cnt 56)) op hdr buf.length := by
  obtain ⟨B, rfl⟩ := bb_nat hinv
  exact (run_refill hinv hn hnl hc hip hres).1

theorem run_back_i {buf old fast : List Int} {nin ip0 cnt0 op0 bb ip cnt op hdr res ilim olim : Int}
    (hinv : BlockLoop buf old nin ip0 cnt0 op0 bb ip cnt op hdr buf.length)
    (hn : 0 ≤ nin) (hnl : nin ≤ buf.length) (hc : 11 ≤ cnt) (hip : ip + 7 ≤ nin)
    (hres : res = streamBits buf (8 * (ip - 1)) 64) (hilim : ilim = nin - 48) (holim : olim = buf.length - 640)
    (hm1 : ¬ilim < ip + IntTy.i64.wrap (BitOp.apply .i64 .ashr (63 - cnt) 3)) (hm2 : ¬olim < op)
    (hop : nin + 1025 ≤ op) :
    RunLoop buf old nin ip0 cnt0 op0
      (IntTy.u64.wrap (BitOp.apply .u64 .or bb
        (IntTy.u64.wrap (BitOp.apply .u64 .shl res (IntTy.u8.wrap (IntTy.i64.wrap (BitOp.apply .i64 .and cnt 63)))))))
      (ip + IntTy.i64.wrap (BitOp.apply .i64 .ashr (63 - cnt) 3))
      (IntTy.i64.wrap (BitOp.apply .i64 .or cnt 56)) op hdr fast⟦((bb.toNat % 2048 : Nat) : Int) + 1⟧ ilim olim
      fast := by
  obtain ⟨B, rfl⟩ := bb_nat hinv
  rw [Int.toNat_natCast]
  exact run_back hinv hn hnl hc hip hres hilim holim hm1 hm2 hop

theorem run_entry {buf fast : List Int} {nin bb0 ip0 cnt0 op0 hdr res : Int}
    (hn : 0 ≤ nin) (hop : nin + 1025 ≤ op0) (hopl : op0 + 640 ≤ buf.length) (hip : ip0 + 48 ≤ nin)
    (hw : Window (buf.take nin.toNat) bb0 ip0 cnt0) (hres : res = streamBits buf (8 * (ip0 - 1)) 64) :
    RunLoop buf buf nin ip0 cnt0 op0
      (IntTy.u64.wrap (BitOp.apply .u64 .or bb0
        (IntTy.u64.wrap (BitOp.apply .u64 .shl res (IntTy.u8.wrap (IntTy.i64.wrap (BitOp.apply .i64 .and cnt0 63)))))))
      (ip0 + IntTy.i64.wrap (BitOp.apply .i64 .ashr (63 - cnt0) 3))
      (IntTy.i64.wrap (BitOp.apply .i64 .or cnt0 56)) op0 hdr
      fast⟦IntTy.u64.wrap (BitOp.apply .u64 .and
        (IntTy.u64.wrap (BitOp.apply .u64 .or bb0
          (IntTy.u64.wrap (BitOp.apply .u64 .shl res
            (IntTy.u8.wrap (IntTy.i64.wrap (BitOp.apply .i64 .and cnt0 63))))))) 2047) + 1⟧
      (nin - 48) (buf.length - 640) fast := by
  have hinv := loop_refl buf nin ip0 cnt0 op0 hdr bb0 hn (by vjl_lia) (by vjl_lia) (by vjl_lia) hw
  have R := run_refill_i hinv hn (by vjl_lia) hw.low (by vjl_lia) hres
  obtain ⟨e1, e2⟩ := refill_eqs cnt0 hw.low hw.high
  rw [and2047_eq]
  have hb := u64_bounds (IntTy.wrap_inRange .u64 (BitOp.apply .u64 .or bb0
    (IntTy.u64.wrap (BitOp.apply .u64 .shl res (IntTy.u8.wrap (IntTy.i64.wrap (BitOp.apply .i64 .and cnt0 63)))))))
  generalize IntTy.u64.wrap (BitOp.apply .u64 .or bb0
    (IntTy.u64.wrap (BitOp.apply .u64 .shl res (IntTy.u8.wrap (IntTy.i64.wrap (BitOp.apply .i64 .and cnt0 63)))))) =
    BB at R hb ⊢
  have hlo := hw.low; have hhi := hw.high
  refine ⟨R, rfl, rfl, by rw [e2]; vjl_lia, by rw [e1]; vjl_lia, hop, by vjl_lia, ?_⟩
  rw [Int.toNat_of_nonneg hb.1]

theorem run_back2 {buf old buf2 fast : List Int}
    {nin ip0 cnt0 op0 bb ip cnt op hdr e ilim olim bb2 cnt2 op2 res : Int}
    (inv : RunLoop buf old nin ip0 cnt0 op0 bb ip cnt op hdr e ilim olim fast) (hn : 0 ≤ nin)
    (M : BlockLoop buf2 old nin ip0 cnt0 op0 bb2 ip cnt2 op2 hdr buf2.length)
    (hc2 : 11 ≤ cnt2) (hop2 : op ≤ op2)
    (hres : res = streamBits buf2 (8 * (ip - 1)) 64)
    (hm1 : ¬ilim < ip + IntTy.i64.wrap (BitOp.apply .i64 .ashr (63 - cnt2) 3)) (hm2 : ¬olim < op2) :
    RunLoop buf2 old nin ip0 cnt0 op0
      (IntTy.u64.wrap (BitOp.apply .u64 .or bb2
        (IntTy.u64.wrap (BitOp.apply .u64 .shl res (IntTy.u8.wrap (IntTy.i64.wrap (BitOp.apply .i64 .and cnt2 63)))))))
      (ip + IntTy.i64.wrap (BitOp.apply .i64 .ashr (63 - cnt2) 3))
      (IntTy.i64.wrap (BitOp.apply .i64 .or cnt2 56)) op2 hdr fast⟦((bb2.toNat % 2048 : Nat) : Int) + 1⟧ ilim olim
      fast := by
  have hl : (buf2.length : Int) = buf.length := by rw [M.len, inv.inv.len]
  have := inv.op_lo; have := inv.op_hi; have := inv.olim_eq; have := inv.ip_hi
  exact run_back_i M hn (by vjl_lia) hc2 (by vjl_lia) hres inv.ilim_eq (by rw [inv.olim_eq, hl]) hm1 hm2 (by vjl_lia)

theorem run_exit2 {buf old buf2 fast : List Int}
    {nin ip0 cnt0 op0 bb ip cnt op hdr e ilim olim bb2 cnt2 op2 res : Int}
    (inv : RunLoop buf old nin ip0 cnt0 op0 bb ip cnt op hdr e ilim olim fast) (hn : 0 ≤ nin)
    (M : BlockLoop buf2 old nin ip0 cnt0 op0 bb2 ip cnt2 op2 hdr buf2.length)
    (hres : res = streamBits buf2 (8 * (ip - 1)) 64) :
    BlockLoop buf2 old nin ip0 cnt0 op0
      (IntTy.u64.wrap (BitOp.apply .u64 .or bb2
        (IntTy.u64.wrap (BitOp.apply .u64 .shl res (IntTy.u8.wrap (IntTy.i64.wrap (BitOp.apply .i64 .and cnt2 63)))))))
      (ip + IntTy.i64.wrap (BitOp.apply .i64 .ashr (63 - cnt2) 3))
      (IntTy.i64.wrap (BitOp.apply .i64 .or cnt2 56)) op2 hdr buf2.length := by
  have hl : (buf2.length : Int) = buf.length := by rw [M.len, inv.inv.len]
  have := inv.op_lo; have := inv.op_hi; have := inv.olim_eq; have := inv.ip_hi
  exact run_refill_i M hn (by vjl_lia) M.window.low (by vjl_lia) hres

theorem run_meas2 {buf old buf2 fast : List Int}
    {nin ip0 cnt0 op0 bb ip cnt op hdr e ilim olim bb2 cnt2 op2 : Int}
    (inv : RunLoop buf old nin ip0 cnt0 op0 bb ip cnt op hdr e ilim olim fast)
    (M : BlockLoop buf2 old nin ip0 cnt0 op0 bb2 ip cnt2 op2 hdr buf2.length) (hlt : cnt2 < cnt) :
    Measure.Lt [(8 * nin + 600 - (8 * (ip + IntTy.i64.wrap (BitOp.apply .i64 .ashr (63 - cnt2) 3) - 1) -
        IntTy.i64.wrap (BitOp.apply .i64 .or cnt2 56))).toNat] [(8 * nin + 600 - (8 * (ip - 1) - cnt)).toNat] := by
  have hw := M.window
  obtain ⟨e1, e2⟩ := refill_eqs cnt2 hw.low hw.high
  rw [e1, e2]
  simp only [Measure.Lt, Measure.lt, Measure.maxLength, List.length]
  refine ⟨by decide, Or.inl ?_⟩
  have := inv.ip_hi; have := inv.cnt56; have := hw.low; have := hw.high
  vjl_lia

theorem run_rng2 {buf old buf2 fast : List Int}
    {nin ip0 cnt0 op0 bb ip cnt op hdr e ilim olim bb2 cnt2 op2 : Int}
    (inv : RunLoop buf old nin ip0 cnt0 op0 bb ip cnt op hdr e ilim olim fast)
    (hlen : (old.length : Int) < 2 ^ 56)
    (M : BlockLoop buf2 old nin ip0 cnt0 op0 bb2 ip cnt2 op2 hdr buf2.length) :
    IntTy.i64.InRange (63 - cnt2) ∧ IntTy.i64.InRange (ip + IntTy.i64.wrap (BitOp.apply .i64 .ashr (63 - cnt2) 3)) ∧
      1 ≤ ip ∧ ip + 7 ≤ (buf2.length : Int) := by
  have hw := M.window
  obtain ⟨e1, -⟩ := refill_eqs cnt2 hw.low hw.high
  rw [e1]
  have hl : (buf2.length : Int) = buf.length := by rw [M.len, inv.inv.len]
  have hl0 : (buf.length : Int) = old.length := by rw [inv.inv.len]
  have := inv.op_lo; have := inv.op_hi; have := inv.olim_eq; have := inv.ip_hi; have := hw.low; have := hw.high
  have := hw.start
  simp only [IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, if_true]
  refine ⟨⟨by vjl_lia, by vjl_lia⟩, ⟨by vjl_lia, by vjl_lia⟩, hw.start, by vjl_lia⟩

theorem inflate_run!.proof : inflate_run!.Obligations := by
  vjl_vc
  case «inflate_run!.entry.inv.loop1» =>
    exact run_entry pre₁ pre₂ pre₃ pre₅ pre₇ inflate_load_post
  case «inflate_run!.entry.pre.inflate_load» =>
    have := pre₇.start
    simp only [Obl]
    exact ⟨this, by vjl_lia⟩
  case «inflate_run!.entry.overflow.sub(cnt0)» =>
    have := pre₇.low; have := pre₇.high
    simp only [Obl, IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, if_true]
    constructor <;> vjl_lia
  case «inflate_run!.entry.overflow.add(ip0,cnt0)» =>
    have := pre₇.low; have := pre₇.high
    obtain ⟨e1, -⟩ := refill_eqs cnt0 pre₇.low pre₇.high
    rw [e1]
    simp only [Obl, IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, if_true]
    constructor <;> vjl_lia
  case «inflate_run!.entry.convert.i64(bb0,res,cnt0)» =>
    rw [and2047_eq]
    simp only [Obl, IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, if_true]
    constructor <;> vjl_lia
  case «inflate_run!.entry.overflow.add(bb0,res,cnt0)» =>
    rw [and2047_eq]
    simp only [Obl, IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, if_true]
    constructor <;> vjl_lia
  case «inflate_run!.entry.bounds.fast[bb0,res,cnt0]» =>
    rw [and2047_eq]
    simp only [Obl]
    constructor <;> vjl_lia
  case «inflate_run!.loop1.pre.inflate_uent!» =>
    have hf : e / 32768 % 2 = 0 := by
      rw [← flag15 e e_range]; with_reducible assumption
    obtain ⟨q1, q2, q3, q4⟩ := run_pre (e := e) inv.inv pre₆ pre₈ pre₁₀ (by rw [inv.pre, pre_cast])
    have := inv.op_lo; have := inv.op_hi; have := inv.olim_eq; have := inv.cnt56; have := inv.ip_hi
    have hl := inv.inv.len
    simp only [Obl]
    exact ⟨(by repeat' (first | assumption | constructor)), pre₁, by vjl_lia, by vjl_lia,
      by vjl_lia, by vjl_lia, q1, by vjl_lia, q2, q3, pre₉, q4, hf⟩
  case «inflate_run!.loop1.post(bb',ip,cnt',op',-1)» =>
    have hst := st_fail inflate_uent!_post₁ (by with_reducible assumption)
    obtain ⟨f1, f2, f3⟩ := inflate_uent!_post₃ hst
    simp only [Obl]
    exact ⟨by decide, fun h => absurd (by decide) h, fun h => absurd h (by decide),
      fun _ => run_fail inv.inv f1 f2 f3⟩
  case «inflate_run!.loop1.pre.inflate_uent!.2» =>
    have hst := st_ok inflate_uent!_post₁ (by with_reducible assumption)
    obtain ⟨M1, m1, m2, m3, m4, m5⟩ := inflate_uent!_post₂ hst
    have M := inv_trans inv.inv M1
    have hl : (buf'.length : Int) = buf.length := by rw [M1.len]
    obtain ⟨q1, q2, q3, q4⟩ := run_pre M pre₆ pre₈ pre₁₀ m5
    have hr : IntTy.u64.InRange e' := by rw [m5]; exact fast_rng fast fast_elems pre₉ _
    have hf : e' / 32768 % 2 = 0 := by
      rw [← flag15 _ hr]; with_reducible assumption
    have := inv.op_lo; have := inv.op_hi; have := inv.olim_eq; have := inv.cnt56; have := inv.ip_hi
    have hl0 := inv.inv.len
    simp only [Obl]
    exact ⟨(by repeat' (first | assumption | constructor)), pre₁, by vjl_lia, by vjl_lia,
      by vjl_lia, by vjl_lia, q1, by vjl_lia, q2, q3, pre₉, q4, hf⟩
  case «inflate_run!.loop1.post(bb',ip,cnt',op',-1).2» =>
    have hst1 := st_ok inflate_uent!_post₁_1 (by with_reducible assumption)
    obtain ⟨M1, m1, m2, m3, m4, m5⟩ := inflate_uent!_post₂_1 hst1
    have hst := st_fail inflate_uent!_post₁ (by with_reducible assumption)
    obtain ⟨f1, f2, f3⟩ := inflate_uent!_post₃ hst
    simp only [Obl]
    exact ⟨by decide, fun h => absurd (by decide) h, fun h => absurd h (by decide),
      fun _ => run_fail (inv_trans inv.inv M1) f1 f2 f3⟩
  case «inflate_run!.loop1.pre.inflate_load» =>
    have hst1 := st_ok inflate_uent!_post₁_1 (by with_reducible assumption)
    obtain ⟨M1, m1, m2, m3, m4, m5⟩ := inflate_uent!_post₂_1 hst1
    have hst2 := st_ok inflate_uent!_post₁ (by with_reducible assumption)
    obtain ⟨M2, n1, n2, n3, n4, n5⟩ := inflate_uent!_post₂ hst2
    obtain ⟨-, -, r3, r4⟩ := run_rng2 inv pre₄ (inv_trans (inv_trans inv.inv M1) M2)
    simp only [Obl]
    exact ⟨r3, r4⟩
  case «inflate_run!.loop1.overflow.sub(cnt')» =>
    have hst1 := st_ok inflate_uent!_post₁_1 (by with_reducible assumption)
    obtain ⟨M1, m1, m2, m3, m4, m5⟩ := inflate_uent!_post₂_1 hst1
    have hst2 := st_ok inflate_uent!_post₁ (by with_reducible assumption)
    obtain ⟨M2, n1, n2, n3, n4, n5⟩ := inflate_uent!_post₂ hst2
    exact (run_rng2 inv pre₄ (inv_trans (inv_trans inv.inv M1) M2)).1
  case «inflate_run!.loop1.overflow.add(ip,cnt')» =>
    have hst1 := st_ok inflate_uent!_post₁_1 (by with_reducible assumption)
    obtain ⟨M1, m1, m2, m3, m4, m5⟩ := inflate_uent!_post₂_1 hst1
    have hst2 := st_ok inflate_uent!_post₁ (by with_reducible assumption)
    obtain ⟨M2, n1, n2, n3, n4, n5⟩ := inflate_uent!_post₂ hst2
    exact (run_rng2 inv pre₄ (inv_trans (inv_trans inv.inv M1) M2)).2.1
  case «inflate_run!.loop1.post(_,_,_,op',1)» =>
    have hst1 := st_ok inflate_uent!_post₁_1 (by with_reducible assumption)
    obtain ⟨M1, m1, m2, m3, m4, m5⟩ := inflate_uent!_post₂_1 hst1
    have hst2 := st_ok inflate_uent!_post₁ (by with_reducible assumption)
    obtain ⟨M2, n1, n2, n3, n4, n5⟩ := inflate_uent!_post₂ hst2
    simp only [Obl]
    exact ⟨by decide, fun _ => run_exit2 inv pre₁ (inv_trans (inv_trans inv.inv M1) M2) inflate_load_post,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  case «inflate_run!.loop1.post(_,_,_,op',1).2» =>
    have hst1 := st_ok inflate_uent!_post₁_1 (by with_reducible assumption)
    obtain ⟨M1, m1, m2, m3, m4, m5⟩ := inflate_uent!_post₂_1 hst1
    have hst2 := st_ok inflate_uent!_post₁ (by with_reducible assumption)
    obtain ⟨M2, n1, n2, n3, n4, n5⟩ := inflate_uent!_post₂ hst2
    simp only [Obl]
    exact ⟨by decide, fun _ => run_exit2 inv pre₁ (inv_trans (inv_trans inv.inv M1) M2) inflate_load_post,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  case «inflate_run!.loop1.inv.loop1» =>
    have hst1 := st_ok inflate_uent!_post₁_1 (by with_reducible assumption)
    obtain ⟨M1, m1, m2, m3, m4, m5⟩ := inflate_uent!_post₂_1 hst1
    have hst2 := st_ok inflate_uent!_post₁ (by with_reducible assumption)
    obtain ⟨M2, n1, n2, n3, n4, n5⟩ := inflate_uent!_post₂ hst2
    have := inv.cnt56
    rw [n5]
    exact run_back2 inv pre₁ (inv_trans (inv_trans inv.inv M1) M2) (by vjl_lia) (by vjl_lia) inflate_load_post
      (by with_reducible assumption) (by with_reducible assumption)
  case «inflate_run!.loop1.measure.loop1» =>
    have hst1 := st_ok inflate_uent!_post₁_1 (by with_reducible assumption)
    obtain ⟨M1, m1, m2, m3, m4, m5⟩ := inflate_uent!_post₂_1 hst1
    have hst2 := st_ok inflate_uent!_post₁ (by with_reducible assumption)
    obtain ⟨M2, n1, n2, n3, n4, n5⟩ := inflate_uent!_post₂ hst2
    exact run_meas2 inv (inv_trans (inv_trans inv.inv M1) M2) (by vjl_lia)
  case «inflate_run!.loop1.pre.inflate_load.2» =>
    have hst1 := st_ok inflate_uent!_post₁ (by with_reducible assumption)
    obtain ⟨M1, m1, m2, m3, m4, m5⟩ := inflate_uent!_post₂ hst1
    obtain ⟨-, -, r3, r4⟩ := run_rng2 inv pre₄ (inv_trans inv.inv M1)
    simp only [Obl]
    exact ⟨r3, r4⟩
  case «inflate_run!.loop1.overflow.sub(cnt').2» =>
    have hst1 := st_ok inflate_uent!_post₁ (by with_reducible assumption)
    obtain ⟨M1, m1, m2, m3, m4, m5⟩ := inflate_uent!_post₂ hst1
    exact (run_rng2 inv pre₄ (inv_trans inv.inv M1)).1
  case «inflate_run!.loop1.overflow.add(ip,cnt').2» =>
    have hst1 := st_ok inflate_uent!_post₁ (by with_reducible assumption)
    obtain ⟨M1, m1, m2, m3, m4, m5⟩ := inflate_uent!_post₂ hst1
    exact (run_rng2 inv pre₄ (inv_trans inv.inv M1)).2.1
  case «inflate_run!.loop1.post(_,_,_,op',1).3» =>
    have hst1 := st_ok inflate_uent!_post₁ (by with_reducible assumption)
    obtain ⟨M1, m1, m2, m3, m4, m5⟩ := inflate_uent!_post₂ hst1
    simp only [Obl]
    exact ⟨by decide, fun _ => run_exit2 inv pre₁ (inv_trans inv.inv M1) inflate_load_post,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  case «inflate_run!.loop1.post(_,_,_,op',1).4» =>
    have hst1 := st_ok inflate_uent!_post₁ (by with_reducible assumption)
    obtain ⟨M1, m1, m2, m3, m4, m5⟩ := inflate_uent!_post₂ hst1
    simp only [Obl]
    exact ⟨by decide, fun _ => run_exit2 inv pre₁ (inv_trans inv.inv M1) inflate_load_post,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  case «inflate_run!.loop1.inv.loop1.2» =>
    have hst1 := st_ok inflate_uent!_post₁ (by with_reducible assumption)
    obtain ⟨M1, m1, m2, m3, m4, m5⟩ := inflate_uent!_post₂ hst1
    have := inv.cnt56
    rw [m5]
    exact run_back2 inv pre₁ (inv_trans inv.inv M1) (by vjl_lia) (by vjl_lia) inflate_load_post
      (by with_reducible assumption) (by with_reducible assumption)
  case «inflate_run!.loop1.measure.loop1.2» =>
    have hst1 := st_ok inflate_uent!_post₁ (by with_reducible assumption)
    obtain ⟨M1, m1, m2, m3, m4, m5⟩ := inflate_uent!_post₂ hst1
    exact run_meas2 inv (inv_trans inv.inv M1) (by vjl_lia)
  case «inflate_run!.loop1.pre.inflate_lent!» =>
    have h15 : e / 32768 % 2 = 1 := by
      have h : ¬IntTy.u64.wrap (BitOp.apply .u64 .and (IntTy.u64.wrap (BitOp.apply .u64 .lshr e 15)) 1) = 0 := by
        with_reducible assumption
      rw [flag15 e e_range] at h
      exact mod2_one _ h
    have h14 : e / 16384 % 2 = 1 := by
      have h : IntTy.u64.wrap (BitOp.apply .u64 .and (IntTy.u64.wrap (BitOp.apply .u64 .lshr e 14)) 1) ≠ 0 := by
        with_reducible assumption
      rw [flag14 e e_range] at h
      exact mod2_one _ h
    obtain ⟨q1, q2, q3, q4⟩ := run_pre (e := e) inv.inv pre₆ pre₈ pre₁₀ (by rw [inv.pre, pre_cast])
    have := inv.op_lo; have := inv.op_hi; have := inv.olim_eq; have := inv.cnt56; have := inv.ip_hi
    have hl := inv.inv.len
    simp only [Obl]
    exact ⟨(by repeat' (first | assumption | constructor)), pre₁, by vjl_lia, by vjl_lia,
      by vjl_lia, by vjl_lia, q1, inv.cnt56, q2, q3, pre₉, q4, h15, h14⟩
  case «inflate_run!.loop1.post(bb',ip,cnt',op',-1).3» =>
    have hst := st_fail3 inflate_lent!_post₁ (by with_reducible assumption)
    obtain ⟨f1, f2, f3⟩ := inflate_lent!_post₄ hst
    simp only [Obl]
    exact ⟨by decide, fun h => absurd (by decide) h, fun h => absurd h (by decide),
      fun _ => run_fail inv.inv f1 f2 f3⟩
  case «inflate_run!.loop1.post(bb',ip,cnt',op',0)» =>
    have hst := st_one3 inflate_lent!_post₁ (by with_reducible assumption) (by with_reducible assumption)
    obtain ⟨g1, g2, g3, g4⟩ := inflate_lent!_post₂ hst
    have := inv.op_hi; have := inv.olim_eq; have := inv.ip_hi
    simp only [Obl]
    rw [g1, g2, g3, g4]
    exact ⟨by decide, fun _ => inv.inv, fun _ => ⟨inv.cnt56, by vjl_lia, by vjl_lia⟩, fun h => absurd h (by decide)⟩
  case «inflate_run!.loop1.pre.inflate_load.3» =>
    have hst1 := st_ok3 inflate_lent!_post₁ (by with_reducible assumption) (by with_reducible assumption)
    obtain ⟨M1, m1, m2, m3, m4, m5⟩ := inflate_lent!_post₃ hst1
    obtain ⟨-, -, r3, r4⟩ := run_rng2 inv pre₄ (inv_trans inv.inv M1)
    simp only [Obl]
    exact ⟨r3, r4⟩
  case «inflate_run!.loop1.overflow.sub(cnt').3» =>
    have hst1 := st_ok3 inflate_lent!_post₁ (by with_reducible assumption) (by with_reducible assumption)
    obtain ⟨M1, m1, m2, m3, m4, m5⟩ := inflate_lent!_post₃ hst1
    exact (run_rng2 inv pre₄ (inv_trans inv.inv M1)).1
  case «inflate_run!.loop1.overflow.add(ip,cnt').3» =>
    have hst1 := st_ok3 inflate_lent!_post₁ (by with_reducible assumption) (by with_reducible assumption)
    obtain ⟨M1, m1, m2, m3, m4, m5⟩ := inflate_lent!_post₃ hst1
    exact (run_rng2 inv pre₄ (inv_trans inv.inv M1)).2.1
  case «inflate_run!.loop1.post(_,_,_,op',1).5» =>
    have hst1 := st_ok3 inflate_lent!_post₁ (by with_reducible assumption) (by with_reducible assumption)
    obtain ⟨M1, m1, m2, m3, m4, m5⟩ := inflate_lent!_post₃ hst1
    simp only [Obl]
    exact ⟨by decide, fun _ => run_exit2 inv pre₁ (inv_trans inv.inv M1) inflate_load_post,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  case «inflate_run!.loop1.post(_,_,_,op',1).6» =>
    have hst1 := st_ok3 inflate_lent!_post₁ (by with_reducible assumption) (by with_reducible assumption)
    obtain ⟨M1, m1, m2, m3, m4, m5⟩ := inflate_lent!_post₃ hst1
    simp only [Obl]
    exact ⟨by decide, fun _ => run_exit2 inv pre₁ (inv_trans inv.inv M1) inflate_load_post,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  case «inflate_run!.loop1.inv.loop1.3» =>
    have hst1 := st_ok3 inflate_lent!_post₁ (by with_reducible assumption) (by with_reducible assumption)
    obtain ⟨M1, m1, m2, m3, m4, m5⟩ := inflate_lent!_post₃ hst1
    have := inv.cnt56
    rw [m5]
    exact run_back2 inv pre₁ (inv_trans inv.inv M1) (by vjl_lia) (by vjl_lia) inflate_load_post
      (by with_reducible assumption) (by with_reducible assumption)
  case «inflate_run!.loop1.measure.loop1.3» =>
    have hst1 := st_ok3 inflate_lent!_post₁ (by with_reducible assumption) (by with_reducible assumption)
    obtain ⟨M1, m1, m2, m3, m4, m5⟩ := inflate_lent!_post₃ hst1
    exact run_meas2 inv (inv_trans inv.inv M1) (by vjl_lia)
  case «inflate_run!.loop1.post(bb,ip,cnt,op,0)» =>
    have := inv.op_hi; have := inv.olim_eq; have := inv.ip_hi
    simp only [Obl]
    exact ⟨by decide, fun _ => inv.inv, fun _ => ⟨inv.cnt56, by vjl_lia, by vjl_lia⟩, fun h => absurd h (by decide)⟩
  all_goals try (
    simp only [Obl, IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, if_true]
    constructor <;> vjl_lia)

end Inflate
