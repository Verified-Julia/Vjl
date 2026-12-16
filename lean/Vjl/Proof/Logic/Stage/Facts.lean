/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Route
import Vjl.Proof.Logic.Stage.Obligations

open Lean Meta Elab Tactic

namespace Vjl.Logic

theorem inRange_i8 {x : Int} : IntTy.i8.InRange x ↔ -128 ≤ x ∧ x ≤ 127 := Iff.rfl
theorem inRange_i16 {x : Int} : IntTy.i16.InRange x ↔ -32768 ≤ x ∧ x ≤ 32767 := Iff.rfl
theorem inRange_i32 {x : Int} : IntTy.i32.InRange x ↔ -2147483648 ≤ x ∧ x ≤ 2147483647 := Iff.rfl
theorem inRange_i64 {x : Int} :
    IntTy.i64.InRange x ↔ -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807 := Iff.rfl
theorem inRange_i128 {x : Int} :
    IntTy.i128.InRange x ↔
      -170141183460469231731687303715884105728 ≤ x ∧ x ≤ 170141183460469231731687303715884105727 :=
  Iff.rfl
theorem inRange_u8 {x : Int} : IntTy.u8.InRange x ↔ 0 ≤ x ∧ x ≤ 255 := Iff.rfl
theorem inRange_u16 {x : Int} : IntTy.u16.InRange x ↔ 0 ≤ x ∧ x ≤ 65535 := Iff.rfl
theorem inRange_u32 {x : Int} : IntTy.u32.InRange x ↔ 0 ≤ x ∧ x ≤ 4294967295 := Iff.rfl
theorem inRange_u64 {x : Int} : IntTy.u64.InRange x ↔ 0 ≤ x ∧ x ≤ 18446744073709551615 := Iff.rfl
theorem inRange_u128 {x : Int} :
    IntTy.u128.InRange x ↔ 0 ≤ x ∧ x ≤ 340282366920938463463374607431768211455 := Iff.rfl

theorem min_i8 : IntTy.i8.min = -128 := rfl
theorem max_i8 : IntTy.i8.max = 127 := rfl
theorem min_i16 : IntTy.i16.min = -32768 := rfl
theorem max_i16 : IntTy.i16.max = 32767 := rfl
theorem min_i32 : IntTy.i32.min = -2147483648 := rfl
theorem max_i32 : IntTy.i32.max = 2147483647 := rfl
theorem min_i64 : IntTy.i64.min = -9223372036854775808 := rfl
theorem max_i64 : IntTy.i64.max = 9223372036854775807 := rfl
theorem min_i128 : IntTy.i128.min = -170141183460469231731687303715884105728 := rfl
theorem max_i128 : IntTy.i128.max = 170141183460469231731687303715884105727 := rfl
theorem min_u8 : IntTy.u8.min = 0 := rfl
theorem max_u8 : IntTy.u8.max = 255 := rfl
theorem min_u16 : IntTy.u16.min = 0 := rfl
theorem max_u16 : IntTy.u16.max = 65535 := rfl
theorem min_u32 : IntTy.u32.min = 0 := rfl
theorem max_u32 : IntTy.u32.max = 4294967295 := rfl
theorem min_u64 : IntTy.u64.min = 0 := rfl
theorem max_u64 : IntTy.u64.max = 18446744073709551615 := rfl
theorem min_u128 : IntTy.u128.min = 0 := rfl
theorem max_u128 : IntTy.u128.max = 340282366920938463463374607431768211455 := rfl
theorem bits_i8 : IntTy.i8.bits = 8 := rfl
theorem bits_u8 : IntTy.u8.bits = 8 := rfl
theorem bits_i16 : IntTy.i16.bits = 16 := rfl
theorem bits_u16 : IntTy.u16.bits = 16 := rfl
theorem bits_i32 : IntTy.i32.bits = 32 := rfl
theorem bits_u32 : IntTy.u32.bits = 32 := rfl
theorem bits_i64 : IntTy.i64.bits = 64 := rfl
theorem bits_u64 : IntTy.u64.bits = 64 := rfl
theorem bits_i128 : IntTy.i128.bits = 128 := rfl
theorem bits_u128 : IntTy.u128.bits = 128 := rfl

attribute [grind norm] inRange_i8 inRange_i16 inRange_i32 inRange_i64 inRange_i128
  inRange_u8 inRange_u16 inRange_u32 inRange_u64 inRange_u128
  min_i8 max_i8 min_i16 max_i16 min_i32 max_i32 min_i64 max_i64 min_i128 max_i128
  min_u8 max_u8 min_u16 max_u16 min_u32 max_u32 min_u64 max_u64 min_u128 max_u128
  bits_i8 bits_u8 bits_i16 bits_u16 bits_i32 bits_u32 bits_i64 bits_u64 bits_i128 bits_u128

theorem measure_lt_cons {a b : Nat} {as bs : Measure} :
    Measure.lt (a :: as) (b :: bs) ↔ a < b ∨ (a = b ∧ Measure.lt as bs) := Iff.rfl
theorem measure_lt_nil {bs : Measure} : Measure.lt [] bs ↔ False := Iff.rfl
theorem measure_lt_nil_right {a : Nat} {as : Measure} : Measure.lt (a :: as) [] ↔ True := Iff.rfl

theorem eq_nil_iff_length {α : Type u} {l : List α} : l = [] ↔ l.length = 0 := List.length_eq_zero_iff.symm

theorem mem_irange_of {x a b : Int} (h : a ≤ x ∧ x ≤ b) : x ∈ irange a b := mem_irange.mpr h

namespace Stage

def rangeLemma : Name → Option Name
  | ``IntTy.i8 => some ``inRange_i8
  | ``IntTy.i16 => some ``inRange_i16
  | ``IntTy.i32 => some ``inRange_i32
  | ``IntTy.i64 => some ``inRange_i64
  | ``IntTy.i128 => some ``inRange_i128
  | ``IntTy.u8 => some ``inRange_u8
  | ``IntTy.u16 => some ``inRange_u16
  | ``IntTy.u32 => some ``inRange_u32
  | ``IntTy.u64 => some ``inRange_u64
  | ``IntTy.u128 => some ``inRange_u128
  | _ => none

def omegaLeaf (g : MVarId) (skipRange : Bool := false) : MetaM Unit := do
  let some g ← g.falseOrByContra | return
  g.withContext do
    let mut hyps := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail || (skipRange && d.userName == `range_fact) then continue
      hyps := hyps.push d.toExpr
    Route.omegaOpaque hyps.toList g

def proveArith (p : Expr) : MetaM (Option Expr) := do
  let m ← mkFreshExprSyntheticOpaqueMVar p
  let s ← saveState
  try
    let g := m.mvarId!
    let p := p.consumeMData
    if p.isAppOfArity ``Membership.mem 5 then
      let [g'] ← g.apply (mkConst ``mem_irange_of) | failure
      omegaLeaf g' true
    else
      omegaLeaf g true
    return some (← instantiateMVars m)
  catch _ =>
    s.restore
    return none

def rangeFacts (g : MVarId) : MetaM MVarId := g.withContext do
  let mut hs : Array Hypothesis := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.isAppOfArity ``IntTy.InRange 2 then
      if let .const t _ := (ty.getArg! 0).getAppFn then
        if let some lem := rangeLemma t then
          let pf ← mkAppM ``Iff.mp #[← mkAppOptM lem #[ty.getArg! 1], d.toExpr]
          hs := hs.push { userName := `range_fact, type := ← inferType pf, value := pf }
  if hs.isEmpty then return g
  let (_, g) ← g.assertHypotheses hs
  return g

partial def subterms (e : Expr) (p : Expr → Bool) (acc : Array Expr := #[]) : Array Expr :=
  let acc := if p e && !acc.contains e then acc.push e else acc
  match e with
  | .app f a => subterms a p (subterms f p acc)
  | .forallE _ t b _ | .lam _ t b _ => if b.hasLooseBVars then subterms t p acc else subterms b p (subterms t p acc)
  | .mdata _ b => subterms b p acc
  | _ => acc

def maskFacts (g : MVarId) : MetaM MVarId := g.withContext do
  let mut es := #[← instantiateMVars (← g.getType)]
  for d in ← getLCtx do
    unless d.isImplementationDetail do es := es.push (← instantiateMVars d.type)
  let masked (x : Expr) : Bool :=
    x.isAppOfArity ``IntTy.wrap 2 && !x.hasLooseBVars && (x.getArg! 1).isAppOfArity ``BitOp.apply 4 &&
      ((x.getArg! 1).getArg! 1).isConstOf ``BitOp.and && ((x.getArg! 1).getArg! 3).int?.isSome
  let mut seen : Array Expr := #[]
  let mut hs : Array Hypothesis := #[]
  for e in es do
    for x in subterms e masked do
      unless seen.contains x do
        seen := seen.push x
        let ap := x.getArg! 1
        if let some pf ← VC.applyDecided (mkApp3 (mkConst ``BitOp.wrap_and_range) (x.getArg! 0) (ap.getArg! 2) (ap.getArg! 3)) then
          hs := hs.push { userName := `mask_fact, type := ← inferType pf, value := pf }
  if hs.isEmpty then return g
  let (_, g) ← g.assertHypotheses hs
  return g

def idxArgs (e : Expr) : Array Expr :=
  (subterms e (fun x => x.isAppOfArity ``idx 4 && !x.hasLooseBVars)).map (·.getArg! 3)

def condFact (h t : Expr) : MetaM (Option Expr) := do
  let ty ← whnfR (← inferType (mkApp h t))
  let .forallE _ a b _ := ty | return none
  if b.hasLooseBVars then return none
  let a := a.consumeMData
  unless a.isAppOfArity ``Membership.mem 5 do return none
  let r := (a.getArg! 3).consumeMData
  unless r.isAppOfArity ``irange 2 do return none
  let lo := r.getArg! 0
  let hi := r.getArg! 1
  let prem := mkApp2 (mkConst ``And) (← mkAppM ``LE.le #[lo, t]) (← mkAppM ``LE.le #[t, hi])
  withLocalDeclD `hk prem fun hk => do
    mkLambdaFVars #[hk] (mkApp2 h t (mkApp4 (mkConst ``mem_irange_of) t lo hi hk))

def instFacts (g : MVarId) : MetaM (Array Hypothesis × Array Hypothesis) := g.withContext do
  let target ← instantiateMVars (← g.getType)
  let ts := idxArgs target
  if ts.isEmpty then return (#[], #[])
  let cache : Std.HashMap Expr (Option Expr) := {}
  let mut cache := cache
  let mut hs : Array Hypothesis := #[]
  let mut cs : Array Hypothesis := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    let .forallE _ dom _ _ := ty | continue
    unless dom.isConstOf ``Int do continue
    for t in ts do
      let mut pf := mkApp d.toExpr t
      let mut cur ← whnfR (← inferType pf)
      let mut ok := true
      while cur.isArrow do
        let .forallE _ a b _ := cur | break
        if !(← isProp a) then ok := false; break
        let q ← match cache[a]? with
          | some q => pure q
          | none => do
            let q ← proveArith a
            cache := cache.insert a q
            pure q
        match q with
        | some q => pf := mkApp pf q; cur := b
        | none => ok := false; break
      if ok then
        let ty' ← instantiateMVars (← inferType pf)
        unless ty'.hasLooseBVars do
          hs := hs.push { userName := d.userName, type := ty', value := pf }
      else if cs.size < 2 then
        if let some c ← condFact d.toExpr t then
          let cty ← inferType c
          let idxs := subterms cty (fun x => x.isAppOfArity ``idx 4 && !x.hasLooseBVars)
          if idxs.any (fun x => (subterms target (· == x)).size > 0) then
            cs := cs.push { userName := d.userName, type := cty, value := c }
  return (hs, cs)

def assertAll (g : MVarId) (hs : Array Hypothesis) : MetaM MVarId := do
  if hs.isEmpty then return g
  let (_, g) ← g.assertHypotheses hs
  return g

end Stage

end Vjl.Logic
