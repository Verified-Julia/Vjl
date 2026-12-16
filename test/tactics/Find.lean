/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Tactic
import Vjl.Proof.Logic.Reify
import Vjl.Proof.Logic.Sound
open Vjl Vjl.Logic

namespace Find
def find.fn : Fn := ⟨37, [
  .set 9 (.prim PrimTag.vecLength [.var 1]),
  .set 10 (.prim (PrimTag.unitRange .i64) [.const (.int .i64 1), .var 9]),
  .set 3 (.prim (PrimTag.rangeFirst .i64) [.var 10]),
  .set 12 (.arg (.var 3)),
  .set 13 (.prim PrimTag.egal [.var 12, .const .nothing]),
  .set 14 (.prim PrimTag.not [.var 13]),
  .gotoIfNot (.var 14) 23,
  .set 16 (.arg (.var 3)),
  .set 4 (.prim (PrimTag.field 1) [.var 16]),
  .set 18 (.prim (PrimTag.field 2) [.var 16]),
  .cut [false, true, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  .set 24 (.arg (.var 4)),
  .set 25 (.prim PrimTag.vecGet [.var 1, .var 24]),
  .set 26 (.prim PrimTag.eq [.var 25, .var 2]),
  .gotoIfNot (.var 26) 17,
  .set 28 (.arg (.var 4)),
  .ret (.var 28),
  .set 3 (.prim (PrimTag.rangeNext .i64) [.var 10, .var 18]),
  .set 31 (.arg (.var 3)),
  .set 32 (.prim PrimTag.egal [.var 31, .const .nothing]),
  .set 33 (.prim PrimTag.not [.var 32]),
  .gotoIfNot (.var 33) 23,
  .goto 7,
  .ret (.const (.int .i64 0))
]⟩
def prog : Program := ⟨[find.fn], [], none⟩

vjl_reify R := prog

example : R.fns.head?.map (·.code) = some find.fn.code := rfl

def Post (v : List Int) (x r : Int) : Prop :=
  (r = 0 ∧ ∀ k : Int, 1 ≤ k → k ≤ v.length → v⟦k⟧ ≠ x) ∨ (1 ≤ r ∧ r ≤ v.length ∧ v⟦r⟧ = x)

def Inv (v : List Int) (x i : Int) (it : Int × Int × Unit) (st : Int) : Prop :=
  i = st ∧ it.1 ≤ i ∧ i ≤ it.2.1 ∧ it.1 = 1 ∧ it.2.1 = v.length ∧ ∀ k : Int, 1 ≤ k → k < i → v⟦k⟧ ≠ x

def sig : Sig := { params := [.sym 16, .vec (.int .i64), .int .i64], names := ["find", "v", "x"], ret := .int .i64 }

def loop1 : TCut sig where
  name := "loop1"
  nvars := 37
  live := [(1, "v", .param 1), (2, "x", .param 2), (4, "i", .val (.int .i64)),
    (10, "i_iter", .val (.struct 1 [.int .i64, .int .i64])), (18, "i_state", .val (.int .i64))]
  inv := fun ⟨_, v, x, _⟩ _ ⟨i, it, st, _⟩ => Inv v x i it st
  measure := fun ⟨_, v, _, _⟩ _ ⟨i, _⟩ => [0, (v.length - i).toNat]

def spec : TSpec where
  name := "find"
  sig := sig
  pre := fun _ => True
  post := fun ⟨_, v, x, _⟩ _ r => Post v x r
  cuts := [(10, loop1)]

def A : TAnnot := { specs := [some spec], ranks := [0], fuel := 25 }

/--
info: case «find.entry.post(0)».«find.entry.post»
v : List Int
x : Int
v_elems : ∀ (x : Int), x ∈ v → IntTy.i64.InRange x
v_len : IntTy.i64.InRange ↑v.length
x_range : IntTy.i64.InRange x
a✝ : max (↑v.length) 0 < 1
⊢ Obl Kind.post "find.entry.post(0)" (Post v x 0)
case «find.entry.inv.loop1»
v : List Int
x : Int
v_elems : ∀ (x : Int), x ∈ v → IntTy.i64.InRange x
v_len : IntTy.i64.InRange ↑v.length
x_range : IntTy.i64.InRange x
a✝ : ¬max (↑v.length) 0 < 1
⊢ Obl Kind.inv "find.entry.inv.loop1" (Inv v x 1 (1, max (↑v.length) 0, ()) 1)
case «find.loop1.bounds.v[i]».«find.loop1.bounds»
v : List Int
x : Int
v_elems : ∀ (x : Int), x ∈ v → IntTy.i64.InRange x
v_len : IntTy.i64.InRange ↑v.length
x_range : IntTy.i64.InRange x
i : Int
i_iter : Int × Int × Unit
i_state : Int
i_range : IntTy.i64.InRange i
a✝¹ : IntTy.i64.InRange i_iter.fst
a✝ : IntTy.i64.InRange i_iter.snd.fst
i_state_range : IntTy.i64.InRange i_state
inv : Inv v x i i_iter i_state
⊢ Obl Kind.bounds "find.loop1.bounds.v[i]" (1 ≤ i ∧ i ≤ ↑v.length)
case «find.loop1.post(i)».«find.loop1.post»
v : List Int
x : Int
v_elems : ∀ (x : Int), x ∈ v → IntTy.i64.InRange x
v_len : IntTy.i64.InRange ↑v.length
x_range : IntTy.i64.InRange x
i : Int
i_iter : Int × Int × Unit
i_state : Int
i_range : IntTy.i64.InRange i
a✝² : IntTy.i64.InRange i_iter.fst
a✝¹ : IntTy.i64.InRange i_iter.snd.fst
i_state_range : IntTy.i64.InRange i_state
inv : Inv v x i i_iter i_state
a✝ : v⟦i⟧ = x
⊢ Obl Kind.post "find.loop1.post(i)" (Post v x i)
case «find.loop1.post(0)».«find.loop1.post.2»
v : List Int
x : Int
v_elems : ∀ (x : Int), x ∈ v → IntTy.i64.InRange x
v_len : IntTy.i64.InRange ↑v.length
x_range : IntTy.i64.InRange x
i : Int
i_iter : Int × Int × Unit
i_state : Int
i_range : IntTy.i64.InRange i
a✝³ : IntTy.i64.InRange i_iter.fst
a✝² : IntTy.i64.InRange i_iter.snd.fst
i_state_range : IntTy.i64.InRange i_state
inv : Inv v x i i_iter i_state
a✝¹ : ¬v⟦i⟧ = x
a✝ : i_state = i_iter.snd.fst
⊢ Obl Kind.post "find.loop1.post(0)" (Post v x 0)
case «find.loop1.overflow.add(i_state)».«find.loop1.overflow»
v : List Int
x : Int
v_elems : ∀ (x : Int), x ∈ v → IntTy.i64.InRange x
v_len : IntTy.i64.InRange ↑v.length
x_range : IntTy.i64.InRange x
i : Int
i_iter : Int × Int × Unit
i_state : Int
i_range : IntTy.i64.InRange i
a✝³ : IntTy.i64.InRange i_iter.fst
a✝² : IntTy.i64.InRange i_iter.snd.fst
i_state_range : IntTy.i64.InRange i_state
inv : Inv v x i i_iter i_state
a✝¹ : ¬v⟦i⟧ = x
a✝ : ¬i_state = i_iter.snd.fst
⊢ Obl Kind.overflow "find.loop1.overflow.add(i_state)" (IntTy.i64.InRange (i_state + 1))
case «find.loop1.inv.loop1»
v : List Int
x : Int
v_elems : ∀ (x : Int), x ∈ v → IntTy.i64.InRange x
v_len : IntTy.i64.InRange ↑v.length
x_range : IntTy.i64.InRange x
i : Int
i_iter : Int × Int × Unit
i_state : Int
i_range : IntTy.i64.InRange i
a✝³ : IntTy.i64.InRange i_iter.fst
a✝² : IntTy.i64.InRange i_iter.snd.fst
i_state_range : IntTy.i64.InRange i_state
inv : Inv v x i i_iter i_state
a✝¹ : ¬v⟦i⟧ = x
a✝ : ¬i_state = i_iter.snd.fst
⊢ Obl Kind.inv "find.loop1.inv.loop1" (Inv v x (i_state + 1) i_iter (i_state + 1))
case «find.loop1.measure.loop1»
v : List Int
x : Int
v_elems : ∀ (x : Int), x ∈ v → IntTy.i64.InRange x
v_len : IntTy.i64.InRange ↑v.length
x_range : IntTy.i64.InRange x
i : Int
i_iter : Int × Int × Unit
i_state : Int
i_range : IntTy.i64.InRange i
a✝³ : IntTy.i64.InRange i_iter.fst
a✝² : IntTy.i64.InRange i_iter.snd.fst
i_state_range : IntTy.i64.InRange i_state
inv : Inv v x i i_iter i_state
a✝¹ : ¬v⟦i⟧ = x
a✝ : ¬i_state = i_iter.snd.fst
⊢ Obl Kind.measure "find.loop1.measure.loop1"
    (Measure.Lt [0, (↑v.length - (i_state + 1)).toNat] [0, (↑v.length - i).toNat])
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

theorem vc_of_svc (h : SVC R A 0) : VC prog A.toAnnot 0 spec.toFnSpec :=
  SVC.sound R.denotes (fun _ _ _ h => by simp [A] at h) h spec rfl

end Find

