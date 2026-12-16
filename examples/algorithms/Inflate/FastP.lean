import Inflate.StepP

open Vjl Vjl.Logic

namespace Inflate

theorem block_pre {buf old : List Int} {nin ip0 cnt0 op0 bb ip cnt op hdr : Int}
    {littab distab litsorted litcount distsorted distcount : List Int}
    (hinv : BlockLoop buf old nin ip0 cnt0 op0 bb ip cnt op hdr buf.length)
    (hp0 : 0 ≤ 8 * (ip0 - 1) - cnt0) (hlen : (old.length : Int) < 2 ^ 56)
    (htabs : BlockTabs (old.take nin.toNat) hdr littab distab litsorted litcount distsorted distcount) :
    nin + 1 ≤ op ∧ op ≤ buf.length + 1 ∧ (buf.length : Int) < 2 ^ 56 ∧ ip ≤ nin + 64 ∧
      0 ≤ 8 * (ip - 1) - cnt ∧ Window (buf.take nin.toNat) bb ip cnt ∧
      BlockTabs (buf.take nin.toNat) hdr littab distab litsorted litcount distsorted distcount := by
  have hl := hinv.len
  refine ⟨hinv.op_low, hinv.op_high, by rw [hl]; exact hlen, hinv.ip_le, by have := hinv.rel.mono; vjl_lia,
    by rw [hinv.input]; exact hinv.window, by rw [hinv.input]; exact htabs⟩

theorem block_post {buf old buf2 : List Int} {nin ip0 cnt0 op0 bb ip cnt op hdr : Int}
    {b i c o st : Int}
    (hinv : BlockLoop buf old nin ip0 cnt0 op0 bb ip cnt op hdr buf.length)
    (p1 : buf2.length = buf.length) (p2 : buf2.take nin.toNat = buf.take nin.toNat)
    (p3 : st = 0 ∨ st = -1)
    (p4 : st = 0 → Window (buf.take nin.toNat) b i c ∧ i ≤ nin + 9 ∧
      nin + 1 ≤ o ∧ o ≤ buf2.length + 1 ∧
      Rel (buf.take nin.toNat) nin (8 * (ip - 1) - cnt) hdr (outOf buf nin op)
        (8 * (i - 1) - c) (eobNext (buf.take nin.toNat) hdr) (outOf buf2 nin o))
    (p5 : st ≠ 0 →
      Fails (buf.take nin.toNat) nin (buf2.length - nin) (8 * (ip - 1) - cnt) hdr (outOf buf nin op)) :
    buf2.length = old.length ∧ buf2.take nin.toNat = old.take nin.toNat ∧ (st = 0 ∨ st = -1) ∧
      (st = 0 → Window (old.take nin.toNat) b i c ∧ i ≤ nin + 9 ∧
        nin + 1 ≤ o ∧ o ≤ buf2.length + 1 ∧
        Rel (old.take nin.toNat) nin (8 * (ip0 - 1) - cnt0) hdr (outOf old nin op0)
          (8 * (i - 1) - c) (eobNext (old.take nin.toNat) hdr) (outOf buf2 nin o)) ∧
      (st ≠ 0 →
        Fails (old.take nin.toNat) nin (buf2.length - nin) (8 * (ip0 - 1) - cnt0) hdr (outOf old nin op0)) := by
  have hin := hinv.input
  refine ⟨p1.trans hinv.len, p2.trans hin, p3, fun h => ?_, fun h => ?_⟩
  · obtain ⟨q1, q2, q3, q4, q5⟩ := p4 h
    rw [hin] at q1 q5
    exact ⟨q1, q2, q3, q4, rel_trans hinv.rel q5⟩
  · have f := p5 h
    rw [hin] at f
    exact fail_trans hinv.rel f

theorem eob_post {buf1 old buf2 : List Int} {nin ip0 cnt0 op0 bb1 ip1 cnt1 op1 hdr bb2 cnt2 op2 : Int}
    (M : BlockLoop buf1 old nin ip0 cnt0 op0 bb1 ip1 cnt1 op1 hdr buf1.length) (hip : ip1 ≤ nin + 9)
    (s1 : buf2 = buf1) (s2 : op2 = op1) (s3 : Window (buf1.take nin.toNat) bb2 ip1 cnt2)
    (s4 : Rel (buf1.take nin.toNat) nin (8 * (ip1 - 1) - cnt1) hdr (outOf buf1 nin op1)
      (8 * (ip1 - 1) - cnt2) (eobNext (buf1.take nin.toNat) hdr) (outOf buf1 nin op1)) :
    buf2.length = old.length ∧ buf2.take nin.toNat = old.take nin.toNat ∧
      (Window (old.take nin.toNat) bb2 ip1 cnt2 ∧ ip1 ≤ nin + 9 ∧ nin + 1 ≤ op2 ∧ op2 ≤ buf2.length + 1 ∧
        Rel (old.take nin.toNat) nin (8 * (ip0 - 1) - cnt0) hdr (outOf old nin op0) (8 * (ip1 - 1) - cnt2)
          (eobNext (old.take nin.toNat) hdr) (outOf buf2 nin op2)) := by
  subst s1 s2
  have hin := M.input
  rw [hin] at s3 s4
  exact ⟨M.len, hin, s3, hip, M.op_low, M.op_high, rel_trans M.rel s4⟩

theorem st_ok3b {st : Int} (h1 : st = 0 ∨ st = 1 ∨ st = -1) (h2 : ¬st = 1) (h3 : ¬st < 0) : st = 0 := by vjl_lia

theorem fast_meas {nin ip cnt ipr cntr cnts : Int} (h1 : 8 * (ip - 1) - cnt ≤ 8 * (ipr - 1) - cntr)
    (h2 : cnts < cntr) (h3 : ip ≤ nin - 48) (h4 : 0 ≤ cnt) :
    Measure.Lt [(8 * nin + 600 - (8 * (ipr - 1) - cnts)).toNat] [(8 * nin + 600 - (8 * (ip - 1) - cnt)).toNat] := by
  simp only [Measure.Lt, Measure.lt, Measure.maxLength, List.length]
  refine ⟨by decide, Or.inl ?_⟩
  vjl_lia

theorem inflate_fast!.proof : inflate_fast!.Obligations := by
  vjl_auto2 keep
  case «inflate_fast!.entry.inv.loop1» =>
    exact loop_refl buf nin ip0 cnt0 op0 hdr bb0 pre₁ pre₂ pre₃ pre₅ pre₇
  case «inflate_fast!.loop1.pre.inflate_run!» =>
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := block_pre inv pre₆ pre₄ pre₈
    simp only [Obl]
    exact ⟨(by repeat' (first | assumption | constructor)), pre₁, by vjl_lia, by vjl_lia,
      b3, by vjl_lia, b5, b6, b7, pre₉, pre₁₀⟩
  case «inflate_fast!.loop1.post(bb',ip',cnt',op',-1)» =>
    have hst := st_fail3 inflate_run!_post₁ (by with_reducible assumption)
    obtain ⟨f1, f2, f3⟩ := inflate_run!_post₄ hst
    obtain ⟨g1, g2, g3⟩ := run_fail inv f1 f2 f3
    simp only [Obl]
    exact ⟨g1, g2, by decide, fun h => absurd h (by decide), fun _ => g3⟩
  case «inflate_fast!.loop1.pre.inflate_block!» =>
    have hst : st = 1 := by with_reducible assumption
    have M := inv_trans inv (inflate_run!_post₂ (by rw [hst]; decide))
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := block_pre M pre₆ pre₄ pre₈
    simp only [Obl]
    exact ⟨(by repeat' (first | assumption | constructor)), pre₁, b1, b2, b3, b4, b5, b6, b7⟩
  case «inflate_fast!.loop1.post(bb',ip',cnt',op',st)» =>
    have hst : st_1 = 1 := by with_reducible assumption
    have M := inv_trans inv (inflate_run!_post₂ (by rw [hst]; decide))
    simp only [Obl]
    exact block_post M inflate_block!_post₁ inflate_block!_post₂ inflate_block!_post₃ inflate_block!_post₄
      inflate_block!_post₅
  case «inflate_fast!.loop1.pre.inflate_step!» =>
    have hst : st = 0 := by rcases inflate_run!_post₁ with h | h | h <;> first | exact h | vjl_lia
    have M := inv_trans inv (inflate_run!_post₂ (by rw [hst]; decide))
    obtain ⟨q1, q2, q3⟩ := inflate_run!_post₃ hst
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := block_pre M pre₆ pre₄ pre₈
    simp only [Obl]
    exact ⟨(by repeat' (first | assumption | constructor)), pre₁, b1, by vjl_lia, b3, b4, b5, q1, b6, b7⟩
  case «inflate_fast!.loop1.post(bb',ip',cnt',op',0)» =>
    have hst : st_1 = 0 := by rcases inflate_run!_post₁ with h | h | h <;> first | exact h | vjl_lia
    have M := inv_trans inv (inflate_run!_post₂ (by rw [hst]; decide))
    obtain ⟨q1, q2, q3⟩ := inflate_run!_post₃ hst
    have hs : st = 1 := by with_reducible assumption
    obtain ⟨s1, s2, s3, s4⟩ := inflate_step!_post₃ hs
    obtain ⟨e1, e2, e3⟩ := eob_post M (by vjl_lia) s1 s2 s3 s4
    simp only [Obl]
    exact ⟨e1, e2, by decide, fun _ => e3, fun h => absurd (by decide) h⟩
  case «inflate_fast!.loop1.post(bb',ip',cnt',op',-1).2» =>
    have hst : st_1 = 0 := by rcases inflate_run!_post₁ with h | h | h <;> first | exact h | vjl_lia
    have M := inv_trans inv (inflate_run!_post₂ (by rw [hst]; decide))
    have hs := st_fail3 inflate_step!_post₁ (by with_reducible assumption)
    obtain ⟨f1, f2, f3⟩ := inflate_step!_post₄ hs
    obtain ⟨g1, g2, g3⟩ := run_fail M f1 f2 f3
    simp only [Obl]
    exact ⟨g1, g2, by decide, fun h => absurd h (by decide), fun _ => g3⟩
  case «inflate_fast!.loop1.inv.loop1» =>
    have hst : st_1 = 0 := by rcases inflate_run!_post₁ with h | h | h <;> first | exact h | vjl_lia
    have M := inv_trans inv (inflate_run!_post₂ (by rw [hst]; decide))
    have hs := st_ok3b inflate_step!_post₁ (by with_reducible assumption) (by with_reducible assumption)
    exact inv_trans M (inflate_step!_post₂ hs).1
  case «inflate_fast!.loop1.measure.loop1» =>
    have hst : st_1 = 0 := by rcases inflate_run!_post₁ with h | h | h <;> first | exact h | vjl_lia
    have R := inflate_run!_post₂ (by rw [hst]; decide)
    have hs := st_ok3b inflate_step!_post₁ (by with_reducible assumption) (by with_reducible assumption)
    have hc1 : ip ≤ nin - 48 := by with_reducible assumption
    exact fast_meas R.rel.mono (inflate_step!_post₂ hs).2.1 hc1 inv.window.low
  case «inflate_fast!.loop1.pre.inflate_refill» =>
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := block_pre inv pre₆ pre₄ pre₈
    simp only [Obl]
    exact ⟨pre₁, by vjl_lia, b3, by vjl_lia, b6⟩
  case «inflate_fast!.loop1.pre.inflate_step!.2» =>
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := block_pre inv pre₆ pre₄ pre₈
    simp only [Obl]
    exact ⟨(by repeat' (first | assumption | constructor)), pre₁, b1, by vjl_lia, b3, by vjl_lia,
      by vjl_lia, inflate_refill_post₂, inflate_refill_post₁, b7⟩
  case «inflate_fast!.loop1.post(bb',i1,cnt',op',0)» =>
    have hw1 := inflate_refill_post₁
    rw [inv.input] at hw1
    have M := inv_refill inv hw1 inflate_refill_post₃ (by have := inflate_refill_post₄; vjl_lia)
    have hs : st = 1 := by with_reducible assumption
    obtain ⟨s1, s2, s3, s4⟩ := inflate_step!_post₃ hs
    obtain ⟨e1, e2, e3⟩ := eob_post M (by have := inflate_refill_post₄; vjl_lia) s1 s2 s3 s4
    simp only [Obl]
    exact ⟨e1, e2, by decide, fun _ => e3, fun h => absurd (by decide) h⟩
  case «inflate_fast!.loop1.post(bb',i1,cnt',op',-1)» =>
    have hw1 := inflate_refill_post₁
    rw [inv.input] at hw1
    have M := inv_refill inv hw1 inflate_refill_post₃ (by have := inflate_refill_post₄; vjl_lia)
    have hs := st_fail3 inflate_step!_post₁ (by with_reducible assumption)
    obtain ⟨f1, f2, f3⟩ := inflate_step!_post₄ hs
    obtain ⟨g1, g2, g3⟩ := run_fail M f1 f2 f3
    simp only [Obl]
    exact ⟨g1, g2, by decide, fun h => absurd h (by decide), fun _ => g3⟩
  case «inflate_fast!.loop1.inv.loop1.2» =>
    have hw1 := inflate_refill_post₁
    rw [inv.input] at hw1
    have M := inv_refill inv hw1 inflate_refill_post₃ (by have := inflate_refill_post₄; vjl_lia)
    have hs := st_ok3b inflate_step!_post₁ (by with_reducible assumption) (by with_reducible assumption)
    exact inv_trans M (inflate_step!_post₂ hs).1
  case «inflate_fast!.loop1.pre.inflate_block!.2» =>
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := block_pre inv pre₆ pre₄ pre₈
    simp only [Obl]
    exact ⟨(by repeat' (first | assumption | constructor)), pre₁, b1, b2, b3, b4, b5, b6, b7⟩
  case «inflate_fast!.loop1.pre.inflate_block!.3» =>
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := block_pre inv pre₆ pre₄ pre₈
    simp only [Obl]
    exact ⟨(by repeat' (first | assumption | constructor)), pre₁, b1, b2, b3, b4, b5, b6, b7⟩
  case «inflate_fast!.loop1.post(bb',ip',cnt',op',st).2» =>
    simp only [Obl]
    exact block_post inv inflate_block!_post₁ inflate_block!_post₂ inflate_block!_post₃ inflate_block!_post₄
      inflate_block!_post₅
  case «inflate_fast!.loop1.post(bb',ip',cnt',op',st).3» =>
    simp only [Obl]
    exact block_post inv inflate_block!_post₁ inflate_block!_post₂ inflate_block!_post₃ inflate_block!_post₄
      inflate_block!_post₅
  all_goals try (
    have := inv.window.low; have := inv.window.high; have := inv.op_low; have := inv.op_high; have := inv.ip_le
    have := inv.len
    simp only [Obl, IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, if_true]
    constructor <;> vjl_lia)

end Inflate
