import Inflate.Program

open Vjl Vjl.Logic

namespace Inflate

set_option maxHeartbeats 400000 in
theorem inflate!.proof : inflate!.Obligations := by
  vjl_vc
  all_goals
    try (rename MainLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ => hm)
    try dsimp only at *
  all_goals try (
    obtain ⟨old, hold, hm'⟩ : ∃ old, old = _ ∧ MainLoop buf old nin bb ip cnt op final littab distab litsorted litcount
        distsorted distcount := ⟨_, rfl, hm⟩
    subst hold
    clear hm
    rename MainLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ => hm)
  all_goals try (
    have hin := hm.input
    have hn0 := hm.nin0
    have hnl := hm.ninl
    have hbl := hm.bl
    have hlen := hm.len
    have hipb := hm.ipb
    have hpos := hm.pos
    have hopl := hm.opl
    have hoph := hm.oph
    have hwin := hm.window
    have hd := length_take_toNat old nin hn0 hnl)
  all_goals try (simp only [hm.input] at *)
  all_goals try (
    have hc64 := inflate_refill_post₁.high
    have hrel := hm.rel
    have hfin : final = false := by
      have h : ¬final = true := by with_reducible assumption
      simpa using h
    rw [hfin] at hrel
    simp only [Bool.false_eq_true, if_false] at hrel
    rw [← inflate_refill_post₃] at hrel
    have f0 := win_field0 inflate_refill_post₁ 1 (by vjl_lia) 1 (by norm_num)
    have fk := win_field inflate_refill_post₁ 1 2 (by vjl_lia) (by vjl_lia) 3 (by norm_num)
    push_cast at f0 fk
    rw [bits_one] at f0
    simp only [f0, fk] at *
    have hkb := bits_lt (List.take nin.toNat old) ((8 * (i1 - 1) - c1) + 1) 2
    push_cast at hkb
    have hws := win_shift inflate_refill_post₁ 3 (by vjl_lia) (by vjl_lia)
    have e3 : 8 * (i1 - 1) - (c1 - 3) - 3 = (8 * (i1 - 1) - c1) := by ring
    have e4 : 8 * (i1 - 1) - (c1 - 3) = (8 * (i1 - 1) - c1) + 3 := by ring
    try simp only [e3] at *
    try simp only [e4] at *)
  case «inflate!.entry.inv.loop1» =>
    simp only [inflate!.requires, Vjl.Contract.present] at pre
    obtain ⟨⟨h0, h1⟩, h2⟩ := pre
    have ho : outOf buf nin (nin + 1) = [] := by
      unfold outOf; rw [show nin + 1 - nin - 1 = 0 by ring]; rfl
    refine ⟨⟨rfl, rfl, h0, h1, by norm_num at h2 ⊢; vjl_lia, ⟨le_rfl, by norm_num, le_rfl, ⟨0, le_rfl, by norm_num, rfl⟩⟩,
      by vjl_lia, by norm_num, by vjl_lia, by vjl_lia, ?_, ⟨by vjl_lia, by vjl_lia, by rw [List.length_replicate]; rfl, by rw [List.length_replicate]; rfl,
        by rw [List.length_replicate]; rfl, by rw [List.length_replicate]; rfl,
        fun x hx => by rw [List.eq_of_mem_replicate hx]; norm_num, fun x hx => by rw [List.eq_of_mem_replicate hx]; norm_num⟩⟩, ?_⟩
    · rw [ho, show 8 * ((1 : Int) - 1) - 0 = 0 by rfl]
      simp only [Bool.false_eq_true, if_false]
      exact ⟨le_rfl, fun _ => same_refl _ _ _ _, fun h _ => by vjl_lia⟩
    · have hj : junk.length = Int.toNat 2048 := by with_reducible assumption
      rw [hj]; norm_num
  case «inflate!.loop1.post(-1)» =>
    have hS : 8 * (i1 - 1) - c1 + 3 ≤ 8 * nin → (sstored (List.take nin.toNat old) (8 * (i1 - 1) - c1) (salign ((8 * (i1 - 1) - c1) + 3))).2.2.1 = -1 ∨ ((sstored (List.take nin.toNat old) (8 * (i1 - 1) - c1) (salign ((8 * (i1 - 1) - c1) + 3))).2.2.1 = 3 ∧
        ((buf'.length : Int)) < op + (sstored (List.take nin.toNat old) (8 * (i1 - 1) - c1) (salign ((8 * (i1 - 1) - c1) + 3))).2.2.2.1 - 1) := by
      have h := inflate_stored!_post₅
      exact h (by vjl_lia)
    have ho := outOf_len buf nin op hn0 hopl hoph
    refine ens_fail old buf' nin hn0 hnl (by rw [inflate_stored!_post₁, hlen]) ?_
    exact it_stored_fail hd hrel (by vjl_lia) (by assumption) (fun h => by
      rcases hS h with e | ⟨e1, e2⟩
      · exact Or.inl e
      · exact Or.inr ⟨e1, by rw [inflate_stored!_post₁] at e2; vjl_lia⟩)
  case «inflate!.loop1.pre.inflate_refill» =>
    exact ⟨hn0, by vjl_lia, by vjl_lia, by vjl_lia, hwin⟩
  case «inflate!.loop1.pre.inflate_stored!» =>
    refine ⟨hn0, by vjl_lia, by vjl_lia, by vjl_lia, by vjl_lia, inflate_refill_post₁.start, by vjl_lia, by vjl_lia, hopl, by vjl_lia⟩
  case «inflate!.loop1.post(-1).2» =>
    have hst : sst = 0 := by
      vjl_lia
    have hSok := inflate_stored!_post₄ hst
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hSok
    obtain ⟨u1, u2, u3, u4⟩ := stored_succ (List.take nin.toNat old) (8 * (i1 - 1) - c1) (by vjl_lia) a1
    have : IntTy.i64.wrap (BitOp.apply .i64 .ashr 0 3) = 0 := by decide
    lia
  case «inflate!.loop1.inv.loop1» =>
    have hst : sst = 0 := by
      vjl_lia
    have hk0 : bits (List.take nin.toNat old) ((8 * (i1 - 1) - c1) + 1) 2 = 0 := by with_reducible assumption
    have hSok := inflate_stored!_post₄ hst
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hSok
    obtain ⟨u1, u2, u3, u4⟩ := stored_succ (List.take nin.toNat old) (8 * (i1 - 1) - c1) (by vjl_lia) a1
    have hrel' := it_stored_ok hd hrel (by vjl_lia) hk0 a1
    refine ⟨⟨by rw [inflate_stored!_post₁, hlen], by rw [inflate_stored!_post₂], hn0, hnl, hbl, ⟨le_rfl, by norm_num, by vjl_lia, ⟨0, le_rfl, by norm_num, rfl⟩⟩,
      by vjl_lia, by vjl_lia, by vjl_lia, by rw [inflate_stored!_post₁]; vjl_lia, ?_, hm.arrs⟩, inv₂⟩
    rw [show 8 * (ip1 - 1) - 0 = (sstored (List.take nin.toNat old) (8 * (i1 - 1) - c1) (salign ((8 * (i1 - 1) - c1) + 3))).1 by vjl_lia, a7]
    simp only [decide_eq_true_eq]
    exact hrel'
  case «inflate!.loop1.measure.loop1» =>
    have hst : sst = 0 := by
      vjl_lia
    have hSok := inflate_stored!_post₄ hst
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hSok
    obtain ⟨u1, u2, u3, u4⟩ := stored_succ (List.take nin.toNat old) (8 * (i1 - 1) - c1) (by vjl_lia) a1
    simp only [Measure.Lt, Measure.lt, Measure.maxLength, List.length]
    refine ⟨by decide, Or.inl ?_⟩
    vjl_lia
  case «inflate!.loop1.post(-1).3» =>
    have hk3 : bits (List.take nin.toNat old) ((8 * (i1 - 1) - c1) + 1) 2 = 3 := by with_reducible assumption
    exact ens_fail old buf nin hn0 hnl hlen (it_hdr_fail hd hrel (by vjl_lia) (hdr_bad _ _ (Or.inl hk3)))
  case «inflate!.loop1.pre.inflate_tables!» =>
    refine ⟨?_, hn0, by vjl_lia, by vjl_lia, by vjl_lia, by vjl_lia, hws, by vjl_lia, by first | trivial | rfl, hm.arrs, inv₂⟩
    simp only [Obl, true_and, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | (with_reducible assumption) | exact Ne.symm (by with_reducible assumption)
  case «inflate!.loop1.post(-1).4» =>
    have hT := inflate_tables!_post₄ (by vjl_lia)
    exact ens_fail old buf nin hn0 hnl hlen (it_hdr_fail hd hrel (by vjl_lia) (hdr_bad _ _ (Or.inr hT)))
  case «inflate!.loop1.pre.inflate_fast!» =>
    have ht0 : tst = 0 := by vjl_lia
    have hT := inflate_tables!_post₅ ht0
    obtain ⟨tw, ti, tbt, tfast, tk1, tk2⟩ := hT
    have hkind : bits (List.take nin.toNat old) ((8 * (i1 - 1) - c1) + 1) 2 = 1 ∨ bits (List.take nin.toNat old) ((8 * (i1 - 1) - c1) + 1) 2 = 2 := by vjl_lia
    obtain ⟨hpq, hok, hbad⟩ := hdr_tab (List.take nin.toNat old) nin (8 * (i1 - 1) - c1) (8 * (ip1 - 1) - cnt1) _ rfl hkind tk1 tk2
    refine ⟨?_, hn0, hopl, by vjl_lia, by vjl_lia, by vjl_lia, by vjl_lia, tw, tbt, by rw [inflate_tables!_post₂]; exact inv₂, tfast⟩
    simp only [Obl, true_and, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | (with_reducible assumption) | exact Ne.symm (by with_reducible assumption)
  case «inflate!.loop1.post(-1).5» =>
    have ht0 : tst = 0 := by vjl_lia
    have hT := inflate_tables!_post₅ ht0
    obtain ⟨tw, ti, tbt, tfast, tk1, tk2⟩ := hT
    have hkind : bits (List.take nin.toNat old) ((8 * (i1 - 1) - c1) + 1) 2 = 1 ∨ bits (List.take nin.toNat old) ((8 * (i1 - 1) - c1) + 1) 2 = 2 := by vjl_lia
    obtain ⟨hpq, hok, hbad⟩ := hdr_tab (List.take nin.toNat old) nin (8 * (i1 - 1) - c1) (8 * (ip1 - 1) - cnt1) _ rfl hkind tk1 tk2
    have fb := inflate_fast!_post₅ (by vjl_lia)
    refine ens_fail old buf' nin hn0 hnl (by rw [inflate_fast!_post₁, hlen]) ?_
    exact it_block_fail hd hrel (by vjl_lia) hpq hok hbad fb
  case «inflate!.loop1.post(-1).6» =>
    have ht0 : tst = 0 := by vjl_lia
    have hT := inflate_tables!_post₅ ht0
    obtain ⟨tw, ti, tbt, tfast, tk1, tk2⟩ := hT
    have hkind : bits (List.take nin.toNat old) ((8 * (i1 - 1) - c1) + 1) 2 = 1 ∨ bits (List.take nin.toNat old) ((8 * (i1 - 1) - c1) + 1) 2 = 2 := by vjl_lia
    obtain ⟨hpq, hok, hbad⟩ := hdr_tab (List.take nin.toNat old) nin (8 * (i1 - 1) - c1) (8 * (ip1 - 1) - cnt1) _ rfl hkind tk1 tk2
    have hB := inflate_fast!_post₄ (by vjl_lia)
    obtain ⟨bw, bi, bo1, bo2, brel⟩ := hB
    have hrel' := it_block_ok hd hrel (by vjl_lia) hpq hok hbad brel
    have k3b := bw.high
    have k3l := bw.low
    have ash : IntTy.i64.wrap (BitOp.apply .i64 .ashr cnt2 3) = cnt2 / 8 := by
      rw [ashr_i64 _ _ k3l (by vjl_lia) (by vjl_lia) (by vjl_lia)]; rfl
    have hc : nin + 1 < ip2 - IntTy.i64.wrap (BitOp.apply .i64 .ashr cnt2 3) := by with_reducible assumption
    rw [ash] at hc
    refine ens_fail old buf' nin hn0 hnl (by rw [inflate_fast!_post₁, hlen]) (fail_dead hrel' (by vjl_lia))
  case «inflate!.loop1.inv.loop1.2» =>
    have ht0 : tst = 0 := by vjl_lia
    have hT := inflate_tables!_post₅ ht0
    obtain ⟨tw, ti, tbt, tfast, tk1, tk2⟩ := hT
    have hkind : bits (List.take nin.toNat old) ((8 * (i1 - 1) - c1) + 1) 2 = 1 ∨ bits (List.take nin.toNat old) ((8 * (i1 - 1) - c1) + 1) 2 = 2 := by vjl_lia
    obtain ⟨hpq, hok, hbad⟩ := hdr_tab (List.take nin.toNat old) nin (8 * (i1 - 1) - c1) (8 * (ip1 - 1) - cnt1) _ rfl hkind tk1 tk2
    have hB := inflate_fast!_post₄ (by vjl_lia)
    obtain ⟨bw, bi, bo1, bo2, brel⟩ := hB
    have hrel' := it_block_ok hd hrel (by vjl_lia) hpq hok hbad brel
    have k3b := bw.high
    have k3l := bw.low
    have ash : IntTy.i64.wrap (BitOp.apply .i64 .ashr cnt2 3) = cnt2 / 8 := by
      rw [ashr_i64 _ _ k3l (by vjl_lia) (by vjl_lia) (by vjl_lia)]; rfl
    have hc : ¬nin + 1 < ip2 - IntTy.i64.wrap (BitOp.apply .i64 .ashr cnt2 3) := by with_reducible assumption
    rw [ash] at hc
    have hm2 := hrel'.mono
    refine ⟨⟨by rw [inflate_fast!_post₁, hlen], by rw [inflate_fast!_post₂], hn0, hnl, hbl, bw, by vjl_lia, by vjl_lia, bo1, bo2, ?_, inflate_tables!_post₁⟩,
      by rw [inflate_tables!_post₂]; exact inv₂⟩
    simp only [decide_eq_true_eq]
    exact hrel'
  case «inflate!.loop1.measure.loop1.2» =>
    have ht0 : tst = 0 := by vjl_lia
    have hT := inflate_tables!_post₅ ht0
    obtain ⟨tw, ti, tbt, tfast, tk1, tk2⟩ := hT
    have hkind : bits (List.take nin.toNat old) ((8 * (i1 - 1) - c1) + 1) 2 = 1 ∨ bits (List.take nin.toNat old) ((8 * (i1 - 1) - c1) + 1) 2 = 2 := by vjl_lia
    obtain ⟨hpq, hok, hbad⟩ := hdr_tab (List.take nin.toNat old) nin (8 * (i1 - 1) - c1) (8 * (ip1 - 1) - cnt1) _ rfl hkind tk1 tk2
    have hB := inflate_fast!_post₄ (by vjl_lia)
    obtain ⟨bw, bi, bo1, bo2, brel⟩ := hB
    have hrel' := it_block_ok hd hrel (by vjl_lia) hpq hok hbad brel
    have k3b := bw.high
    have k3l := bw.low
    have ash : IntTy.i64.wrap (BitOp.apply .i64 .ashr cnt2 3) = cnt2 / 8 := by
      rw [ashr_i64 _ _ k3l (by vjl_lia) (by vjl_lia) (by vjl_lia)]; rfl
    have hm2 := brel.mono
    simp only [Measure.Lt, Measure.lt, Measure.maxLength, List.length]
    refine ⟨by decide, Or.inl ?_⟩
    vjl_lia
  case «inflate!.loop1.goal» =>
    first
      | exact (by with_reducible assumption : ¬IntTy.u64.InRange 3) (u64_in (by norm_num) (by norm_num))
      | exact (by with_reducible assumption : ¬IntTy.u64.InRange 1) (u64_in (by norm_num) (by norm_num))
  case «inflate!.loop1.goal.2» =>
    first
      | exact (by with_reducible assumption : ¬IntTy.u64.InRange 3) (u64_in (by norm_num) (by norm_num))
      | exact (by with_reducible assumption : ¬IntTy.u64.InRange 1) (u64_in (by norm_num) (by norm_num))
  case «inflate!.loop1.post(-1).7» =>
    have hfin : final = true := by
      have h : ¬¬final = true := by with_reducible assumption
      simpa using h
    have hrel := hm.rel
    rw [hfin] at hrel
    simp only [if_true] at hrel
    have hf : 8 * nin < 8 * (ip - 1) - cnt := by with_reducible assumption
    exact ens_fail old buf nin hn0 hnl hlen (fail_dead hrel hf)
  case «inflate!.loop1.post.sub(op,nin)» =>
    have hfin : final = true := by
      have h : ¬¬final = true := by with_reducible assumption
      simpa using h
    have hrel := hm.rel
    rw [hfin] at hrel
    simp only [if_true] at hrel
    exact ens_ok old buf nin _ op hn0 hnl hlen hopl hoph (by vjl_lia) hrel
  case «inflate!.entry.overflow.add(nin)» =>
    simp only [inflate!.requires, Vjl.Contract.present] at pre
    obtain ⟨⟨h0, h1⟩, h2⟩ := pre
    norm_num at h2
    exact i64_in (by vjl_lia) (by vjl_lia)
  case «inflate!.loop1.overflow.sub(ip1)» =>
    have hst : sst = 0 := by
      vjl_lia
    have hSok := inflate_stored!_post₄ hst
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hSok
    obtain ⟨u1, u2, u3, u4⟩ := stored_succ (List.take nin.toNat old) (8 * (i1 - 1) - c1) (by vjl_lia) a1
    have : IntTy.i64.wrap (BitOp.apply .i64 .ashr 0 3) = 0 := by decide
    rw [this]
    exact i64_in (by vjl_lia) (by vjl_lia)
  case «inflate!.loop1.overflow.sub(ip2,cnt2)» =>
    have ht0 : tst = 0 := by vjl_lia
    have hT := inflate_tables!_post₅ ht0
    obtain ⟨tw, ti, tbt, tfast, tk1, tk2⟩ := hT
    have hkind : bits (List.take nin.toNat old) ((8 * (i1 - 1) - c1) + 1) 2 = 1 ∨ bits (List.take nin.toNat old) ((8 * (i1 - 1) - c1) + 1) 2 = 2 := by vjl_lia
    obtain ⟨hpq, hok, hbad⟩ := hdr_tab (List.take nin.toNat old) nin (8 * (i1 - 1) - c1) (8 * (ip1 - 1) - cnt1) _ rfl hkind tk1 tk2
    have hB := inflate_fast!_post₄ (by vjl_lia)
    obtain ⟨bw, bi, bo1, bo2, brel⟩ := hB
    have hrel' := it_block_ok hd hrel (by vjl_lia) hpq hok hbad brel
    have k3b := bw.high
    have k3l := bw.low
    have ash : IntTy.i64.wrap (BitOp.apply .i64 .ashr cnt2 3) = cnt2 / 8 := by
      rw [ashr_i64 _ _ k3l (by vjl_lia) (by vjl_lia) (by vjl_lia)]; rfl
    rw [ash]
    have k2s := bw.start
    have k38 : 0 ≤ cnt2 / 8 ∧ cnt2 / 8 ≤ 8 := by constructor <;> vjl_lia
    exact i64_in (by vjl_lia) (by vjl_lia)
  all_goals try (have := hwin.low; have := hwin.high; have := hwin.start)
  all_goals first
    | exact i64_in (by vjl_lia) (by vjl_lia)
    | exact u64_in (by norm_num) (by norm_num)
    | (simp only [Obl, IntTy.max, IntTy.signed, IntTy.bits, if_true]; norm_num)
    | (simp only [Obl]; norm_num)
    | skip

end Inflate
