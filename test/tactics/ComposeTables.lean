/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Tactic
import Vjl.Proof.Logic.Reify
open Vjl Vjl.Logic

namespace ComposeTables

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

vjl_reify R := prog

def comp (a b : List Int) : List Int := b.map fun x => a⟦x⟧

def Pre (left right : List Int) : Prop :=
  ∀ k ∈ irange 1 right.length, 1 ≤ right⟦k⟧ ∧ right⟦k⟧ ≤ left.length

structure CompLoop (left right : List Int) (i n : Int) (result : List Int) : Prop where
  len_n : n = right.length
  lo : 0 ≤ i
  hi : i ≤ n
  len : result.length = right.length
  done : ∀ k ∈ irange 1 i, result⟦k⟧ = left⟦right⟦k⟧⟧

def sig : Sig :=
  { params := [.sym 17, .vec (.int .i64), .vec (.int .i64)], names := ["compose_tables", "left", "right"],
    ret := .vec (.int .i64), fresh := true }

def loop1 : TCut sig where
  name := "loop1"
  nvars := 31
  live := [(1, "left", .param 1), (2, "right", .param 2), (3, "i", .val (.int .i64)),
    (4, "n", .val (.int .i64)), (5, "result", .fresh (.vec (.int .i64)))]
  inv := fun ⟨_, left, right, _⟩ _ ⟨i, n, result, _⟩ => CompLoop left right i n result
  measure := fun _ _ ⟨i, n, _⟩ => [(n - i).toNat]

def spec : TSpec where
  name := "compose_tables"
  sig := sig
  pre := fun ⟨_, left, right, _⟩ => Pre left right
  post := fun ⟨_, left, right, _⟩ _ result => result = comp left right
  cuts := [(3, loop1)]

def A : TAnnot := { specs := [some spec], ranks := [0], fuel := 40 }

/--
info: case «compose_tables.entry.inv.loop1»
left right : List Int
left_elems : ∀ (x : Int), x ∈ left → IntTy.i64.InRange x
left_len : IntTy.i64.InRange ↑left.length
right_elems : ∀ (x : Int), x ∈ right → IntTy.i64.InRange x
right_len : IntTy.i64.InRange ↑right.length
pre : Pre left right
⊢ Obl Kind.inv "compose_tables.entry.inv.loop1" (CompLoop left right 0 (↑right.length) right)
case «compose_tables.loop1.overflow.add(i)».«compose_tables.loop1.overflow»
left right : List Int
left_elems : ∀ (x : Int), x ∈ left → IntTy.i64.InRange x
left_len : IntTy.i64.InRange ↑left.length
right_elems : ∀ (x : Int), x ∈ right → IntTy.i64.InRange x
right_len : IntTy.i64.InRange ↑right.length
pre : Pre left right
i n : Int
result : List Int
i_range : IntTy.i64.InRange i
n_range : IntTy.i64.InRange n
result_elems : ∀ (x : Int), x ∈ result → IntTy.i64.InRange x
result_len : IntTy.i64.InRange ↑result.length
inv : CompLoop left right i n result
a✝ : i < n
⊢ Obl Kind.overflow "compose_tables.loop1.overflow.add(i)" (IntTy.i64.InRange (i + 1))
case «compose_tables.loop1.bounds.right[i]».«compose_tables.loop1.bounds»
left right : List Int
left_elems : ∀ (x : Int), x ∈ left → IntTy.i64.InRange x
left_len : IntTy.i64.InRange ↑left.length
right_elems : ∀ (x : Int), x ∈ right → IntTy.i64.InRange x
right_len : IntTy.i64.InRange ↑right.length
pre : Pre left right
i n : Int
result : List Int
i_range : IntTy.i64.InRange i
n_range : IntTy.i64.InRange n
result_elems : ∀ (x : Int), x ∈ result → IntTy.i64.InRange x
result_len : IntTy.i64.InRange ↑result.length
inv : CompLoop left right i n result
a✝ : i < n
⊢ Obl Kind.bounds "compose_tables.loop1.bounds.right[i]" (1 ≤ i + 1 ∧ i + 1 ≤ ↑right.length)
case «compose_tables.loop1.bounds.left[right,i]».«compose_tables.loop1.bounds.2»
left right : List Int
left_elems : ∀ (x : Int), x ∈ left → IntTy.i64.InRange x
left_len : IntTy.i64.InRange ↑left.length
right_elems : ∀ (x : Int), x ∈ right → IntTy.i64.InRange x
right_len : IntTy.i64.InRange ↑right.length
pre : Pre left right
i n : Int
result : List Int
i_range : IntTy.i64.InRange i
n_range : IntTy.i64.InRange n
result_elems : ∀ (x : Int), x ∈ result → IntTy.i64.InRange x
result_len : IntTy.i64.InRange ↑result.length
inv : CompLoop left right i n result
a✝² : i < n
a✝¹ : 1 ≤ i + 1
a✝ : i + 1 ≤ ↑right.length
⊢ Obl Kind.bounds "compose_tables.loop1.bounds.left[right,i]" (1 ≤ right⟦i + 1⟧ ∧ right⟦i + 1⟧ ≤ ↑left.length)
case «compose_tables.loop1.bounds.result[i]».«compose_tables.loop1.bounds.3»
left right : List Int
left_elems : ∀ (x : Int), x ∈ left → IntTy.i64.InRange x
left_len : IntTy.i64.InRange ↑left.length
right_elems : ∀ (x : Int), x ∈ right → IntTy.i64.InRange x
right_len : IntTy.i64.InRange ↑right.length
pre : Pre left right
i n : Int
result : List Int
i_range : IntTy.i64.InRange i
n_range : IntTy.i64.InRange n
result_elems : ∀ (x : Int), x ∈ result → IntTy.i64.InRange x
result_len : IntTy.i64.InRange ↑result.length
inv : CompLoop left right i n result
a✝⁴ : i < n
a✝³ : 1 ≤ i + 1
a✝² : i + 1 ≤ ↑right.length
a✝¹ : 1 ≤ right⟦i + 1⟧
a✝ : right⟦i + 1⟧ ≤ ↑left.length
⊢ Obl Kind.bounds "compose_tables.loop1.bounds.result[i]" (1 ≤ i + 1 ∧ i + 1 ≤ ↑result.length)
case «compose_tables.loop1.inv.loop1»
left right : List Int
left_elems : ∀ (x : Int), x ∈ left → IntTy.i64.InRange x
left_len : IntTy.i64.InRange ↑left.length
right_elems : ∀ (x : Int), x ∈ right → IntTy.i64.InRange x
right_len : IntTy.i64.InRange ↑right.length
pre : Pre left right
i n : Int
result : List Int
i_range : IntTy.i64.InRange i
n_range : IntTy.i64.InRange n
result_elems : ∀ (x : Int), x ∈ result → IntTy.i64.InRange x
result_len : IntTy.i64.InRange ↑result.length
inv : CompLoop left right i n result
a✝⁶ : i < n
a✝⁵ : 1 ≤ i + 1
a✝⁴ : i + 1 ≤ ↑right.length
a✝³ : 1 ≤ right⟦i + 1⟧
a✝² : right⟦i + 1⟧ ≤ ↑left.length
a✝¹ : 1 ≤ i + 1
a✝ : i + 1 ≤ ↑result.length
⊢ Obl Kind.inv "compose_tables.loop1.inv.loop1" (CompLoop left right (i + 1) n result⟦i + 1 ↦ left⟦right⟦i + 1⟧⟧⟧)
case «compose_tables.loop1.measure.loop1»
left right : List Int
left_elems : ∀ (x : Int), x ∈ left → IntTy.i64.InRange x
left_len : IntTy.i64.InRange ↑left.length
right_elems : ∀ (x : Int), x ∈ right → IntTy.i64.InRange x
right_len : IntTy.i64.InRange ↑right.length
pre : Pre left right
i n : Int
result : List Int
i_range : IntTy.i64.InRange i
n_range : IntTy.i64.InRange n
result_elems : ∀ (x : Int), x ∈ result → IntTy.i64.InRange x
result_len : IntTy.i64.InRange ↑result.length
inv : CompLoop left right i n result
a✝⁶ : i < n
a✝⁵ : 1 ≤ i + 1
a✝⁴ : i + 1 ≤ ↑right.length
a✝³ : 1 ≤ right⟦i + 1⟧
a✝² : right⟦i + 1⟧ ≤ ↑left.length
a✝¹ : 1 ≤ i + 1
a✝ : i + 1 ≤ ↑result.length
⊢ Obl Kind.measure "compose_tables.loop1.measure.loop1" (Measure.Lt [(n - (i + 1)).toNat] [(n - i).toNat])
case «compose_tables.loop1.post(result)».«compose_tables.loop1.post»
left right : List Int
left_elems : ∀ (x : Int), x ∈ left → IntTy.i64.InRange x
left_len : IntTy.i64.InRange ↑left.length
right_elems : ∀ (x : Int), x ∈ right → IntTy.i64.InRange x
right_len : IntTy.i64.InRange ↑right.length
pre : Pre left right
i n : Int
result : List Int
i_range : IntTy.i64.InRange i
n_range : IntTy.i64.InRange n
result_elems : ∀ (x : Int), x ∈ result → IntTy.i64.InRange x
result_len : IntTy.i64.InRange ↑result.length
inv : CompLoop left right i n result
a✝ : ¬i < n
⊢ Obl Kind.post "compose_tables.loop1.post(result)" (result = comp left right)
-/
#guard_msgs in
#vjl_vc SVC R A 0

/--
info: clean: 8 goals
-/
#guard_msgs in
#vjl_vc_clean SVC R A 0

/--
info: kernel accepts the reduced VC; 8 goals
-/
#guard_msgs in
#vjl_vc_kernel SVC R A 0

end ComposeTables
