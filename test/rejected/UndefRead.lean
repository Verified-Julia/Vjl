/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.UndefRead
open Vjl
namespace UndefRead

theorem verified : Claims := by
  intro args h hpre o
  obtain ⟨n, rfl, hn, -⟩ := hpre
  refine ⟨10, ?_⟩
  cases h0 : o [] <;> cases h4 : o [false, false, false, false] <;>
    cases h5 : o [false, false, false, false, false] <;>
    cases h6 : o [false, false, false, false, false, false] <;>
    cases h7 : o [false, false, false, false, false, false, false] <;>
    simp [call, run, Oracle.now, Oracle.next, Program.stmt, Program.entry, prog, undef_read.fn,
      Env.init, Env.arg, Env.args, Env.set, Env.get, Program.exhaust, resume, PrimTag.run,
      PrimTag.impl, PrimTag.mayExhaust, PrimTag.failure, PrimTag.multiStep, Prim.le, Prim.vecUndef,
      Prim.vecGet, vget, assigned, withHeap, Value.undef, IntTy.max, IntTy.signed, IntTy.bits,
      h0, h4, h5, h6, h7, -reduceCtorEq]
  all_goals
    exact Or.inl ⟨.int .i64 0, h ++ [.vec [.sym 0] .big], rfl, n, 0, rfl, hn, rfl,
      (by show IntTy.i64.InRange 0; decide),
      ⟨by simp, fun r hr _ => by simp [List.getElem?_append_left hr]⟩, rfl⟩
end UndefRead
