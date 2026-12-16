/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Model.Exec

open Vjl

example : (PrimTag.add .i16).run [] [.int .i8 1, .int .i8 2] [] = .unsupported := rfl

example : (PrimTag.div .i8).run [] [.int .i8 (-128), .int .i8 (-1)] [.vec []] =
    .exc "DivideError" [.vec []] := rfl

example : (PrimTag.div .i16).run [] [.int .i8 1, .int .i8 0] [] = .unsupported := rfl

example : (PrimTag.checked false none .vecGet).run [] [.ref 0, .int .i64 3] [.vec []] = .unsupported := rfl

example : (PrimTag.ext 0).run [] [.int .i64 1] [] = .unsupported := rfl

example : PrimTag.vecReverseInPlace.run [] [.ref 0] [.vec [.big 1, .big 2, Value.undef, .big 4]] =
    .exc "UndefRefError" [.vec [.big 4, .big 2, Value.undef, .big 1]] := rfl

example : (PrimTag.ext 0).run [fun _ h => .exc "BoundsError" (h ++ [.vec []])] [] [] =
    .exc "BoundsError" [.vec []] := rfl

example : (PrimTag.field 0).run [] [.tuple [.int .i64 3]] [] = .unsupported := rfl

example : (PrimTag.getMut 0).run [] [.ref 0] [.mut 16 [Value.undef]] = .unsupported := rfl

example : PrimTag.guardIndex.run [] [.ref 0, .struct 7 [.int .i64 3, .int .i64 1]] [.vec []] =
    .ok (.bool true) [.vec []] := rfl

example : PrimTag.guardIndex.run [] [.ref 0, .struct 7 [.int .i64 0, .int .i64 0]] [.vec []] =
    .ok (.bool false) [.vec []] := rfl

example : (PrimTag.checked false none .vecSlice).run [] [.ref 0, .struct 7 [.int .i64 0, .int .i64 0]] [.vec []] =
    .unsupported := rfl

example : PrimTag.vecIter.run [] [.ref 0, .int .i64 1] [.vec []] = .ok .nothing [.vec []] := rfl

example : PrimTag.vecIter.run [] [.ref 0, .int .i64 1] [.vec [.int .u64 17]] =
    .ok (.tuple [.int .u64 17, .int .i64 2]) [.vec [.int .u64 17]] := rfl

example : PrimTag.vecIter.run [] [.ref 0, .int .i64 2] [.vec [.int .u64 17]] =
    .ok .nothing [.vec [.int .u64 17]] := rfl

example : PrimTag.vecIter.run [] [.ref 0, .int .i64 2] [.vec [.big 1, Value.undef]] =
    .exc "UndefRefError" [.vec [.big 1, Value.undef]] := rfl
