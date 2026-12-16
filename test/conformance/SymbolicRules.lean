/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Lean
import Vjl.Proof.Logic.Sym

open Lean Meta Elab Command Vjl

run_cmd liftTermElabM do
  let probe := fun (tag : Expr) => do
    forallTelescope (← getConstInfo ``PrimTag.sym).type fun args _ => do
      let out ← withTransparency .all <| whnf (mkAppN (mkConst ``PrimTag.sym)
        #[args[0]!, tag, args[2]!, args[3]!])
      return !out.isConstOf ``Logic.Out.stuck
  for ctor in (← getConstInfoInduct ``PrimTag).ctors do
    forallTelescope (← getConstInfo ctor).type fun args _ => do
      let name := ctor.getString!
      if ← probe (mkAppN (mkConst ctor) args) then
        IO.println s!"rule\t{name}"
      if let some owner := [(``PrimTag.dict, ``DictOp), (``PrimTag.bit1, ``BitFn),
           (``PrimTag.bit2, ``BitOp)].lookup ctor then
        for sub in (← getConstInfoInduct owner).ctors do
          if ← probe (mkAppN (mkConst ctor) (args.set! 0 (mkConst sub))) then
            IO.println s!"rule\t{name}.{sub.getString!}"
