/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Tactic
open Vjl Vjl.Logic

namespace RethrowTest

def idS : TSpec where
  name := "id"
  sig := { params := [.sym 0, (.int .i64)], names := ["id", "x"], ret := (.int .i64) }
  pre := fun _ => True
  post := fun ⟨_, x, _⟩ _ r => r = x

def idA : TAnnot := { specs := [some idS], ranks := [0], fuel := 10 }

def escapeR : RProg := ⟨[⟨3, [
  .rethrow (.const Value.exhaustion)], []⟩], none⟩

/--
info: no goals
-/
#guard_msgs in
#vjl_vc SVC escapeR idA 0

example : SVC escapeR idA 0 := by vjl_vc

def plainR : RProg := ⟨[⟨3, [
  .rethrow (.const (.struct Tag.opaqueException []))], []⟩], none⟩

/--
info: case «id.entry.goal»
id : Unit
x : Int
x_range : IntTy.i64.InRange x
⊢ False
-/
#guard_msgs in
#vjl_vc SVC plainR idA 0

def argR : RProg := ⟨[⟨3, [
  .rethrow (.var 1)], []⟩], none⟩

/--
info: case «id.entry.goal»
id : Unit
x : Int
x_range : IntTy.i64.InRange x
⊢ False
-/
#guard_msgs in
#vjl_vc SVC argR idA 0

def caughtR : RProg := ⟨[⟨3, [
  .enter 2,
  .rethrow (.const Value.exhaustion),
  .ret (.const (.int .i64 0))], []⟩], none⟩

/--
info: case «id.entry.post(0)».«id.entry.post»
x : Int
x_range : IntTy.i64.InRange x
⊢ Obl Kind.post "id.entry.post(0)" (0 = x)
-/
#guard_msgs in
#vjl_vc SVC caughtR idA 0

def caughtPlainR : RProg := ⟨[⟨3, [
  .enter 2,
  .rethrow (.const (.struct Tag.opaqueException [])),
  .ret (.const (.int .i64 0))], []⟩], none⟩

/--
info: case «id.entry.post(0)».«id.entry.post»
x : Int
x_range : IntTy.i64.InRange x
⊢ Obl Kind.post "id.entry.post(0)" (0 = x)
case «id.entry.post(0).2».«id.entry.post.2»
x : Int
x_range : IntTy.i64.InRange x
⊢ Obl Kind.post "id.entry.post(0).2" (0 = x)
-/
#guard_msgs in
#vjl_vc SVC caughtPlainR idA 0

/--
info: kernel accepts the reduced VC; 1 goals
-/
#guard_msgs in
#vjl_vc_kernel SVC caughtR idA 0

def rawS : TSpec where
  name := "pass"
  sig := { params := [.sym 0, .raw], names := ["pass", "e"], ret := .nothing }
  pre := fun _ => True
  post := fun _ _ _ => True

def rawA : TAnnot := { specs := [some rawS], ranks := [0], fuel := 10 }

/--
info: case «pass.entry.unsupported()».«pass.entry.unsupported»
⊢ Obl Kind.unsupported "pass.entry.unsupported()" False
-/
#guard_msgs in
#vjl_vc SVC argR rawA 0

end RethrowTest
