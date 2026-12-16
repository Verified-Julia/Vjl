/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Contracts
import Vjl.Proof.Logic.Sound.Primitives

namespace Vjl.Logic

theorem SVC.sound {P : Program} {ext : List Library} {R : RProg} {A : TAnnot} {f : Nat}
    (hR : R.Denotes ext P) (hL : LibsOk A.libs ext) (H : SVC R A f) :
    ∀ s, A.spec f = some s → VC P A.toAnnot f s.toFnSpec :=
  SVC.sound_of symSound specOutSound hR hL H

end Vjl.Logic
