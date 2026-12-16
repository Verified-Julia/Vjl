/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Tactic
open Vjl Vjl.Logic

namespace VCTest

def incR : RProg := ⟨[⟨3, [.set 2 (.prim (.add .i64) [.var 1, .const (.int .i64 1)]), .ret (.var 2)], []⟩], none⟩

def incS : TSpec where
  name := "inc"
  sig := { params := [.sym 0, (.int .i64)], names := ["inc", "x"], ret := (.int .i64) }
  pre := fun ⟨_, x, _⟩ => x < 100
  post := fun ⟨_, x, _⟩ _ r => r = x + 1

def incA : TAnnot := { specs := [some incS], ranks := [0], fuel := 10 }

/--
info: case «inc.entry.overflow.add(x)».«inc.entry.overflow»
x : Int
x_range : IntTy.i64.InRange x
pre : x < 100
⊢ Obl Kind.overflow "inc.entry.overflow.add(x)" (IntTy.i64.InRange (x + 1))
-/
#guard_msgs in
#vjl_vc SVC incR incA 0

/--
info: clean: 1 goals
-/
#guard_msgs in
#vjl_vc_clean SVC incR incA 0

def absI (x : Int) : Int := if x < 0 then -x else x

def absR : RProg := ⟨[⟨5, [
  .set 2 (.prim .lt [.var 1, .const (.int .i64 0)]),
  .gotoIfNot (.var 2) 4,
  .set 3 (.prim (.neg .i64) [.var 1]),
  .ret (.var 3),
  .ret (.var 1)], []⟩], none⟩

def absS : TSpec where
  name := "abs"
  sig := { params := [.sym 0, (.int .i64)], names := ["abs", "x"], ret := (.int .i64) }
  pre := fun _ => True
  post := fun ⟨_, x, _⟩ _ r => r = absI x

def absA : TAnnot := { specs := [some absS], ranks := [0], fuel := 10 }

/--
info: case «abs.entry.overflow.neg(x)».«abs.entry.overflow»
x : Int
x_range : IntTy.i64.InRange x
a✝ : x < 0
⊢ Obl Kind.overflow "abs.entry.overflow.neg(x)" (IntTy.i64.InRange (-x))
case «abs.entry.post.neg(x)».«abs.entry.post»
x : Int
x_range : IntTy.i64.InRange x
a✝ : x < 0
⊢ Obl Kind.post "abs.entry.post.neg(x)" (-x = absI x)
case «abs.entry.post(x)».«abs.entry.post.2»
x : Int
x_range : IntTy.i64.InRange x
a✝ : ¬x < 0
⊢ Obl Kind.post "abs.entry.post(x)" (x = absI x)
-/
#guard_msgs in
#vjl_vc SVC absR absA 0

def divR : RProg := ⟨[⟨5, [
  .set 3 (.prim (.guardDiv .i64) [.var 1, .var 2]),
  .gotoIfNot (.var 3) 4,
  .set 4 (.prim (.div .i64) [.var 1, .var 2]),
  .ret (.var 4),
  .throw], []⟩], none⟩

def divS : TSpec where
  name := "div"
  sig := { params := [.sym 0, (.int .i64), (.int .i64)], names := ["div", "x", "y"], ret := (.int .i64) }
  pre := fun ⟨_, _, y, _⟩ => 0 < y
  post := fun ⟨_, x, y, _⟩ _ r => r = x.tdiv y

def divA : TAnnot := { specs := [some divS], ranks := [0], fuel := 10 }

/--
info: case «div.entry.div(x,y)».«div.entry.div»
x y : Int
x_range : IntTy.i64.InRange x
y_range : IntTy.i64.InRange y
pre : 0 < y
⊢ Obl Kind.div "div.entry.div(x,y)" (y ≠ 0 ∧ IntTy.i64.InRange (x.tdiv y))
-/
#guard_msgs in
#vjl_vc SVC divR divA 0

def setR : RProg := ⟨[⟨4, [
  .set 3 (.prim .vecSet [.var 1, .const (.int .i64 0), .var 2]),
  .ret (.const .nothing)], []⟩], none⟩

def setS (mods : List Nat) : TSpec where
  name := "set0!"
  sig := { params := [.sym 0, .vec (.int .i64), (.int .i64)], names := ["set0!", "v", "i"], ret := .nothing, mods := mods }
  pre := fun ⟨_, v, i, _⟩ => 1 ≤ i ∧ i ≤ v.length
  post := fun ⟨_, v, i, _⟩ ⟨_, v', _⟩ _ => v' = v.set (i - 1).toNat 0

/--
info: no goals
-/
#guard_msgs in
#vjl_vc SVC setR { specs := [some (setS [1])], ranks := [0], fuel := 10 } 0

/--
info: case «set0!.entry.modifies()».«set0!.entry.modifies»
v : List Int
i : Int
v_elems : ∀ (x : Int), x ∈ v → IntTy.i64.InRange x
v_len : IntTy.i64.InRange ↑v.length
i_range : IntTy.i64.InRange i
pre₁ : 1 ≤ i
pre₂ : i ≤ ↑v.length
⊢ Obl Kind.modifies "set0!.entry.modifies()" False
-/
#guard_msgs in
#vjl_vc SVC setR { specs := [some (setS [])], ranks := [0], fuel := 10 } 0

def moveR : RProg := ⟨[⟨5, [
  .set 3 (.prim .vecGet [.var 2, .const (.int .i64 1)]),
  .set 4 (.prim .vecSet [.var 1, .var 3, .const (.int .i64 1)]),
  .ret (.const .nothing)], []⟩], none⟩

def moveS : TSpec where
  name := "move!"
  sig := { params := [.sym 0, .vec (.int .i64), .vec (.int .i64)], names := ["move!", "v", "w"], ret := .nothing, mods := [1] }
  pre := fun ⟨_, v, w, _⟩ => 1 ≤ v.length ∧ 1 ≤ w.length
  post := fun ⟨_, _, w, _⟩ ⟨_, v', _⟩ _ => v'⟦1⟧ = w⟦1⟧

/--
info: case «move!.entry.bounds.w[1]».«move!.entry.bounds»
v w : List Int
v_elems : ∀ (x : Int), x ∈ v → IntTy.i64.InRange x
v_len : IntTy.i64.InRange ↑v.length
w_elems : ∀ (x : Int), x ∈ w → IntTy.i64.InRange x
w_len : IntTy.i64.InRange ↑w.length
pre₁ : 1 ≤ v.length
pre₂ : 1 ≤ w.length
⊢ Obl Kind.bounds "move!.entry.bounds.w[1]" (1 ≤ 1 ∧ 1 ≤ ↑w.length)
case «move!.entry.bounds.v[1]».«move!.entry.bounds.2»
v w : List Int
v_elems : ∀ (x : Int), x ∈ v → IntTy.i64.InRange x
v_len : IntTy.i64.InRange ↑v.length
w_elems : ∀ (x : Int), x ∈ w → IntTy.i64.InRange x
w_len : IntTy.i64.InRange ↑w.length
pre₁ : 1 ≤ v.length
pre₂ : 1 ≤ w.length
⊢ Obl Kind.bounds "move!.entry.bounds.v[1]" (1 ≤ 1 ∧ 1 ≤ ↑v.length)
case «move!.entry.alias(v_ref,w_ref)».«move!.entry.alias»
v_ref : Nat
v : List Int
w_ref : Nat
w : List Int
v_elems : ∀ (x : Int), x ∈ v → IntTy.i64.InRange x
v_len : IntTy.i64.InRange ↑v.length
w_elems : ∀ (x : Int), x ∈ w → IntTy.i64.InRange x
w_len : IntTy.i64.InRange ↑w.length
pre₁ : 1 ≤ v.length
pre₂ : 1 ≤ w.length
⊢ Obl Kind.alias "move!.entry.alias(v_ref,w_ref)" (v_ref ≠ w_ref)
case «move!.entry.post()».«move!.entry.post»
v w : List Int
v_elems : ∀ (x : Int), x ∈ v → IntTy.i64.InRange x
v_len : IntTy.i64.InRange ↑v.length
w_elems : ∀ (x : Int), x ∈ w → IntTy.i64.InRange x
w_len : IntTy.i64.InRange ↑w.length
pre₁ : 1 ≤ v.length
pre₂ : 1 ≤ w.length
⊢ Obl Kind.post "move!.entry.post()" (v⟦1 ↦ w⟦1⟧⟧⟦1⟧ = w⟦1⟧)
-/
#guard_msgs in
#vjl_vc SVC moveR { specs := [some moveS], ranks := [0], fuel := 10 } 0

def callR : RProg := ⟨[
  ⟨5, [
    .set 2 (.call 1 [.const (.sym 7), .var 1]),
    .set 3 (.call 2 [.const (.sym 8), .var 2]),
    .ret (.var 3)], []⟩,
  ⟨3, [.set 2 (.prim .vecCopy [.var 1]), .ret (.var 2)], []⟩,
  ⟨3, [.set 2 (.prim .vecLength [.var 1]), .ret (.var 2)], []⟩], none⟩

def dupS : TSpec where
  name := "dup"
  sig := { params := [.sym 7, .vec (.int .i64)], names := ["dup", "v"], ret := .vec (.int .i64), fresh := true }
  pre := fun ⟨_, v, _⟩ => v ≠ []
  post := fun ⟨_, v, _⟩ _ r => r = v

def mainS : TSpec where
  name := "main"
  sig := { params := [.sym 6, .vec (.int .i64)], names := ["main", "v"], ret := (.int .i64) }
  pre := fun ⟨_, v, _⟩ => v ≠ []
  post := fun ⟨_, v, _⟩ _ r => r = (v.length : Int)

def callA : TAnnot := { specs := [some mainS, some dupS, none], ranks := [1, 0, 0], fuel := 20 }

/--
info: case «main.entry.post(res)».«main.entry.post»
v : List Int
v_elems : ∀ (x : Int), x ∈ v → IntTy.i64.InRange x
v_len : IntTy.i64.InRange ↑v.length
pre : v ≠ []
res : List Int
dup_post : res = v
⊢ Obl Kind.post "main.entry.post(res)" (↑res.length = ↑v.length)
-/
#guard_msgs in
#vjl_vc SVC callR callA 0

/--
info: clean: 1 goals
-/
#guard_msgs in
#vjl_vc_clean SVC callR callA 0

/--
info: no goals
-/
#guard_msgs in
#vjl_vc SVC callR callA 1

def floatR : RProg := ⟨[⟨3, [
  .set 2 (.prim (.strLength) [.var 1]),
  .ret (.var 2)], []⟩], none⟩

def floatS : TSpec where
  name := "fneg"
  sig := { params := [.sym 0, .float], names := ["fneg", "x"], ret := .float }
  pre := fun _ => True
  post := fun _ _ _ => True

/--
info: case «fneg.entry.unsupported()».«fneg.entry.unsupported»
⊢ Obl Kind.unsupported "fneg.entry.unsupported()" False
-/
#guard_msgs in
#vjl_vc SVC floatR { specs := [some floatS], ranks := [0], fuel := 10 } 0

def loopR : RProg := ⟨[⟨6, [
  .set 3 (.arg (.const (.int .i64 0))),
  .cut [false, true, false, true, false, false],
  .set 4 (.prim .lt [.var 3, .var 1]),
  .gotoIfNot (.var 4) 6,
  .set 3 (.prim (.add .i64) [.var 3, .const (.int .i64 1)]),
  .goto 1,
  .ret (.var 3)], []⟩], none⟩

def Bounded (n i : Int) : Prop := 0 ≤ i ∧ i ≤ n

def countSig : Sig := { params := [.sym 0, (.int .i64)], names := ["count", "n"], ret := (.int .i64) }

def countLoop : TCut countSig where
  name := "loop1"
  nvars := 6
  live := [(1, "n", .param 1), (3, "i", .val (.int .i64))]
  inv := fun ⟨_, n, _⟩ _ ⟨i, _⟩ => Bounded n i
  measure := fun ⟨_, n, _⟩ _ ⟨i, _⟩ => [(n - i).toNat]

def countS : TSpec where
  name := "count"
  sig := countSig
  pre := fun ⟨_, n, _⟩ => 0 ≤ n
  post := fun ⟨_, n, _⟩ _ r => r = n
  cuts := [(1, countLoop)]

/--
info: case «count.entry.inv.loop1»
n : Int
n_range : IntTy.i64.InRange n
pre : 0 ≤ n
⊢ Obl Kind.inv "count.entry.inv.loop1" (Bounded n 0)
case «count.loop1.overflow.add(i)».«count.loop1.overflow»
n : Int
n_range : IntTy.i64.InRange n
pre : 0 ≤ n
i : Int
i_range : IntTy.i64.InRange i
inv : Bounded n i
a✝ : i < n
⊢ Obl Kind.overflow "count.loop1.overflow.add(i)" (IntTy.i64.InRange (i + 1))
case «count.loop1.inv.loop1»
n : Int
n_range : IntTy.i64.InRange n
pre : 0 ≤ n
i : Int
i_range : IntTy.i64.InRange i
inv : Bounded n i
a✝ : i < n
⊢ Obl Kind.inv "count.loop1.inv.loop1" (Bounded n (i + 1))
case «count.loop1.measure.loop1»
n : Int
n_range : IntTy.i64.InRange n
pre : 0 ≤ n
i : Int
i_range : IntTy.i64.InRange i
inv : Bounded n i
a✝ : i < n
⊢ Obl Kind.measure "count.loop1.measure.loop1" (Measure.Lt [(n - (i + 1)).toNat] [(n - i).toNat])
case «count.loop1.post(i)».«count.loop1.post»
n : Int
n_range : IntTy.i64.InRange n
pre : 0 ≤ n
i : Int
i_range : IntTy.i64.InRange i
inv : Bounded n i
a✝ : ¬i < n
⊢ Obl Kind.post "count.loop1.post(i)" (i = n)
-/
#guard_msgs in
#vjl_vc SVC loopR { specs := [some countS], ranks := [0], fuel := 10 } 0

/--
info: clean: 5 goals
-/
#guard_msgs in
#vjl_vc_clean SVC loopR { specs := [some countS], ranks := [0], fuel := 10 } 0

/--
info: kernel accepts the reduced VC; 3 goals
-/
#guard_msgs in
#vjl_vc_kernel SVC absR absA 0

/--
info: kernel accepts the reduced VC; 1 goals
-/
#guard_msgs in
#vjl_vc_kernel SVC divR divA 0

/--
info: kernel accepts the reduced VC; 4 goals
-/
#guard_msgs in
#vjl_vc_kernel SVC moveR { specs := [some moveS], ranks := [0], fuel := 10 } 0

/--
info: kernel accepts the reduced VC; 1 goals
-/
#guard_msgs in
#vjl_vc_kernel SVC callR callA 0

/--
info: kernel accepts the reduced VC; 5 goals
-/
#guard_msgs in
#vjl_vc_kernel SVC loopR { specs := [some countS], ranks := [0], fuel := 10 } 0

def modR : RProg := ⟨[
  ⟨4, [
    .set 2 (.call 1 [.const (.sym 0), .var 1, .const (.int .i64 1)]),
    .set 3 (.prim .vecLength [.var 1]),
    .ret (.var 3)], []⟩,
  ⟨4, [
    .set 3 (.prim .vecSet [.var 1, .const (.int .i64 0), .var 2]),
    .ret (.const .nothing)], []⟩], none⟩

def clearS : TSpec where
  name := "clear1!"
  sig := { params := [.sym 8, .vec (.int .i64)], names := ["clear1!", "v"], ret := .int .i64, mods := [1] }
  pre := fun ⟨_, v, _⟩ => v ≠ []
  post := fun ⟨_, v, _⟩ ⟨_, v', _⟩ r => v'⟦1⟧ = 0 ∧ r = v.length

def modA : TAnnot := { specs := [some clearS, some (setS [1])], ranks := [1, 0], fuel := 10 }

/--
info: case «clear1!.entry.pre.set0!»
v : List Int
v_elems : ∀ (x : Int), x ∈ v → IntTy.i64.InRange x
v_len : IntTy.i64.InRange ↑v.length
pre : v ≠ []
⊢ Obl Kind.pre "clear1!.entry.pre.set0!" (1 ≤ 1 ∧ 1 ≤ ↑v.length)
case «clear1!.entry.post(v')».«clear1!.entry.post»
v : List Int
v_elems : ∀ (x : Int), x ∈ v → IntTy.i64.InRange x
v_len : IntTy.i64.InRange ↑v.length
pre : v ≠ []
v' : List Int
v'_elems : ∀ (x : Int), x ∈ v' → IntTy.i64.InRange x
v'_len : IntTy.i64.InRange ↑v'.length
set0!_post : v' = v.set (Int.toNat 0) 0
⊢ Obl Kind.post "clear1!.entry.post(v')" (v'⟦1⟧ = 0 ∧ ↑v'.length = ↑v.length)
-/
#guard_msgs in
#vjl_vc SVC modR modA 0

/--
info: kernel accepts the reduced VC; 2 goals
-/
#guard_msgs in
#vjl_vc_kernel SVC modR modA 0

def idS : TSpec where
  name := "id"
  sig := { params := [.sym 0, (.int .i64)], names := ["id", "x"], ret := (.int .i64) }
  pre := fun _ => True
  post := fun ⟨_, x, _⟩ _ r => r = x

def idA : TAnnot := { specs := [some idS], ranks := [0], fuel := 10 }

def plainR : RProg := ⟨[⟨3, [
  .set 2 (.arg (.var 1)),
  .ret (.var 2)], []⟩], none⟩

/--
info: no goals
-/
#guard_msgs in
#vjl_vc SVC plainR idA 0

def tryR : RProg := ⟨[⟨3, [
  .enter 4,
  .set 2 (.arg (.var 1)),
  .leave 1,
  .ret (.var 2),
  .ret (.const (.int .i64 0))], []⟩], none⟩

/--
info: case «id.entry.post(0)».«id.entry.post»
x : Int
x_range : IntTy.i64.InRange x
⊢ Obl Kind.post "id.entry.post(0)" (0 = x)
-/
#guard_msgs in
#vjl_vc SVC tryR idA 0

def callTryR : RProg := ⟨[⟨3, [
  .enter 4,
  .set 2 (.call 0 [.const (.sym 0), .var 1]),
  .leave 1,
  .ret (.var 2),
  .ret (.var 1)], []⟩], none⟩

/--
info: case «id.entry.unsupported.exhausted»
x : Int
x_range : IntTy.i64.InRange x
⊢ Obl Kind.unsupported "id.entry.unsupported.exhausted" False
-/
#guard_msgs in
#vjl_vc SVC callTryR idA 0

def wipeS : TSpec where
  name := "wipe"
  sig := { params := [.sym 0, .vec (.int .i64)], names := ["wipe", "v"], ret := .nothing, mods := [1] }
  pre := fun _ => True
  post := fun _ _ _ => True

def wipeA : TAnnot := { specs := [some wipeS], ranks := [0], fuel := 10 }

def wipeR : RProg := ⟨[⟨3, [
  .enter 3,
  .set 2 (.prim (.vecUndef .big) [.const (.int .i64 1)]),
  .leave 1,
  .ret (.const .nothing)], []⟩], none⟩

/--
info: case «wipe.entry.unsupported()».«wipe.entry.unsupported»
v : List Int
v_elems : ∀ (x : Int), x ∈ v → IntTy.i64.InRange x
v_len : IntTy.i64.InRange ↑v.length
⊢ Obl Kind.unsupported "wipe.entry.unsupported()" False
-/
#guard_msgs in
#vjl_vc SVC wipeR wipeA 0

example : SVC incR incA 0 := by
  vjl_vc
  simp only [Obl, IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at x_range ⊢
  lia

example (original current : Bool) (same : current = original) :
    Obl .param "" (decide (original = true) = original) ∧
    Obl .param "" (decide (current = true) = original) := by
  vjl_vc

example (original current : Bool) (same : original = current) :
    Obl .param "" (decide (original = true) = original) ∧
    Obl .param "" (decide (current = true) = original) := by
  vjl_vc
  exact Bool.decide_eq_true.trans same.symm

end VCTest
