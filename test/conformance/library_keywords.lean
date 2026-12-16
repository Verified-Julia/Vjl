/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

def testExt0 : Library := fun _ => fun
  | [.int .i64 original, .bool useAlternative, .int .i64 alternative], h =>
    .ok (.int .i64 (if useAlternative then alternative else original)) h
  | _, _ => .unsupported

def testExt1 : Library := fun _ => fun
  | [.int .i64 _, .int .i64 selected, .int .i64 _], h => .ok (.int .i64 selected) h
  | _, _ => .unsupported

def testExt2 : Library := fun _ => fun
  | [.int .i64 _, .int .i64 _, .int .i64 selected], h => .ok (.int .i64 selected) h
  | _, _ => .unsupported
