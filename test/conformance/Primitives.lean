/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Lean
import Vjl.Model.IR

open Lean in
run_cmd do
  for tag in (← getConstInfoInduct ``Vjl.PrimTag).ctors do
    IO.println tag.getString!
  for (tag, operand) in [(``Vjl.PrimTag.dict, ``Vjl.DictOp), (``Vjl.PrimTag.bit1, ``Vjl.BitFn),
                         (``Vjl.PrimTag.bit2, ``Vjl.BitOp)] do
    for op in (← getConstInfoInduct operand).ctors do
      IO.println s!"{tag.getString!}.{op.getString!}"
