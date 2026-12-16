/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Stage
open Vjl Vjl.Logic

namespace CommandTest

def compose_tables.fn : Fn := ⟨31, [
  .set 5 (.prim PrimTag.vecCopy [.var 2]),
  .set 4 (.prim PrimTag.vecLength [.var 2]),
  .set 3 (.arg (.const (.int .i64 0))),
  .cut [false, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  .set 12 (.arg (.var 3)),
  .set 13 (.arg (.var 4)),
  .set 14 (.prim PrimTag.lt [.var 12, .var 13]),
  .gotoIfNot (.var 14) 29,
  .set 17 (.arg (.var 3)),
  .set 3 (.prim (PrimTag.add .i64) [.var 17, .const (.int .i64 1)]),
  .set 19 (.arg (.var 3)),
  .set 28 (.prim PrimTag.guardIndex [.var 2, .var 19]),
  .gotoIfNot (.var 28) 14,
  .goto 15,
  .throw,
  .set 20 (.prim PrimTag.vecGet [.var 2, .var 19]),
  .set 29 (.prim PrimTag.guardIndex [.var 1, .var 20]),
  .gotoIfNot (.var 29) 19,
  .goto 20,
  .throw,
  .set 21 (.prim PrimTag.vecGet [.var 1, .var 20]),
  .set 22 (.arg (.var 5)),
  .set 23 (.arg (.var 3)),
  .set 30 (.prim PrimTag.guardIndex [.var 22, .var 21, .var 23]),
  .gotoIfNot (.var 30) 26,
  .goto 27,
  .throw,
  .set 24 (.prim PrimTag.vecSet [.var 22, .var 21, .var 23]),
  .goto 3,
  .set 26 (.arg (.var 5)),
  .ret (.var 26)
]⟩

def prog : Program := ⟨[compose_tables.fn], [], none⟩

def compose_tables.hint : String := r#"{ name := "compose_tables", id := 0, nvars := 31,
  params := [("self", (.sym 17)), ("left", (.vec (.int .i64))), ("right", (.vec (.int .i64)))],
  ret := (.vec (.int .i64)), mods := [],
  loops := [{ name := "loop1", pc := 3, line := 28, phase := 0, handlers := [], live := [(1, "left", .param 1), (2, "right", .param 2), (3, "i", .val (.int .i64)), (4, "n", .val (.int .i64)), (5, "result", .val (.vec (.int .i64)))] }],
  lines := [25, 26, 27, 28, 28, 28, 28, 28, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 32, 32] }"#

def comp (a b : List Int) : List Int := b.map fun x => a⟦x⟧

structure CompLoop (left right : List Int) (i n : Int) (result : List Int) : Prop where
  len_n : n = right.length
  lo : 0 ≤ i
  hi : i ≤ n
  len : result.length = right.length
  done : ∀ k ∈ irange 1 i, result⟦k⟧ = left⟦right⟦k⟧⟧

/--
info: compose_tables (function 0, 31 slots)
  self : Ty.sym 17
  left : (Ty.int IntTy.i64).vec
  right : (Ty.int IntTy.i64).vec
  returns (Ty.int IntTy.i64).vec; modifies []
  loop1 at pc 3, line 28:
    left (slot 1) : Live.param 1
    right (slot 2) : Live.param 2
    i (slot 3) : Live.val (Ty.int IntTy.i64)
    n (slot 4) : Live.val (Ty.int IntTy.i64)
    result (slot 5) : Live.val (Ty.int IntTy.i64).vec
-/
#guard_msgs in
#vjl_hint compose_tables

/-- error: vjl: no `vjl_spec` for CommandTest.compose_tables yet -/
#guard_msgs in
vjl_loop compose_tables.loop1 invariant True

/-- error: vjl: no function nope with a hint (looked for nope.hint) -/
#guard_msgs in
vjl_spec nope ensures True

vjl_spec compose_tables returns fresh
  requires ∀ k ∈ irange 1 right.length, 1 ≤ right⟦k⟧ ∧ right⟦k⟧ ≤ left.length
  ensures result = comp left right

/-- error: vjl: CommandTest.compose_tables already has a `vjl_spec` -/
#guard_msgs in
vjl_spec compose_tables ensures True

/-- error: vjl: compose_tables has no loop2; loops: [loop1] -/
#guard_msgs in
vjl_loop compose_tables.loop2 invariant True

/-- error: vjl: k is not live at compose_tables.loop1; live: [left, right, i, n, result] -/
#guard_msgs in
vjl_loop compose_tables.loop1 fresh k invariant True

/-- error: vjl: left is a parameter, not a fresh object -/
#guard_msgs in
vjl_loop compose_tables.loop1 fresh left invariant True

/-- error: Unknown identifier `m` -/
#guard_msgs in
vjl_loop compose_tables.loop1 invariant m = 0

vjl_loop compose_tables.loop1 fresh result
  invariant CompLoop left right i n result
  decreasing n - i

/--
info: def CommandTest.compose_tables.loop1 : TCut compose_tables.sig :=
{ name := "loop1", nvars := 31,
  live :=
    [(1, "left", Live.param 1), (2, "right", Live.param 2), (3, "i", Live.val (Ty.int IntTy.i64)),
      (4, "n", Live.val (Ty.int IntTy.i64)), (5, "result", Live.fresh (Ty.int IntTy.i64).vec)],
  inv := fun xs₀ cur ys => CompLoop xs₀.snd.fst xs₀.snd.snd.fst ys.fst ys.snd.fst ys.snd.snd.fst,
  measure := fun xs₀ cur ys => [(ys.snd.fst - ys.fst).toNat] }
-/
#guard_msgs in
#print compose_tables.loop1

vjl_program

/--
info: def CommandTest.tannot : TAnnot :=
{ specs := [some compose_tables.tspec], ranks := [1], fuel := 32 }
-/
#guard_msgs in
#print tannot

/-- info: CommandTest.compose_tables.of_svc : SVC tprog tannot 0 → compose_tables.TVC -/
#guard_msgs in
#check compose_tables.of_svc

example (entry : compose_tables.entry.Obligations) (loop : compose_tables.loop1.Obligations) :
    compose_tables.Obligations := compose_tables.of_segments entry loop

/-- info: clean: 8 goals -/
#guard_msgs in
#vjl_vc_clean SVC tprog tannot 0

/-- info: kernel accepts the reduced VC; 8 goals -/
#guard_msgs in
#vjl_vc_kernel SVC tprog tannot 0

end CommandTest
