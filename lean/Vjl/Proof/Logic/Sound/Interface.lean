/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sym

namespace Vjl.Logic

def RCtx.Ok (c : RCtx) : Prop :=
  c.np ≤ c.init.length ∧ ∀ i, i < c.np → (getD c.init i .none).stamp.isNew = false

def SymSound : Prop :=
  ∀ (ext : List External) (libs : List TSpec), ExtsOk libs ext →
    ∀ (wrap : Bool) (c : RCtx) (p : PrimTag) (vs : List SVal) (ws : List Value) (st : St) (env : Env) (h : Heap)
      (K : SVal → St → Prop),
      c.Ok → St.Rep c st env h → SVal.Encs st.objs vs ws → (p.symW wrap libs vs st).run K →
      ∃ w h', p.impl ext ws h = some (w, h') ∧
        ∃ v st', st'.regs = st.regs ∧ St.Rep c st' env h' ∧ SVal.Enc st'.objs v w ∧ K v st'

def SpecOutSound : Prop :=
  ∀ (c : RCtx) (sg : TSpec) (lt : Ty.Ms sg.sig.params → Out → Out) (L : Ty.Ms sg.sig.params → Prop)
    (vs : List SVal) (ws : List Value) (st : St) (env : Env) (h : Heap) (K : SVal → St → Prop),
    (∀ xs o K', (lt xs o).run K' → L xs ∧ o.run K') →
    c.Ok → St.Rep c st env h → SVal.Encs st.objs vs ws → (specOut sg lt vs st).run K →
    sg.rawSpec.pre ws h ∧ (∀ xs, Ty.HoldsAll h sg.sig.params ws xs → L xs) ∧
      ∀ w h', sg.rawSpec.post ws h w h' →
        ∃ v st', st'.regs = st.regs ∧ St.Rep c st' env h' ∧ SVal.Enc st'.objs v w ∧ K v st'

end Vjl.Logic
