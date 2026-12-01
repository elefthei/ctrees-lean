/- SPDX-License-Identifier: MIT -/
module

public import CTree.Eq.Trans

/-! Visible constructors reached through finite silent prefixes (← Eq/Visible.v). -/

@[expose] public section
universe u v
namespace CTree
open Event (Effect)
variable {E C : Effect.{u}} {X : Type (max u v)}

inductive visible : CTree.{u,v} E C X → CTree.{u,v} E C X → Prop
  | br {t c k} (x : C.O c) {u} : Exposes t (.br c k) → visible (k x) u → visible t u
  | guard {t t' u} : Exposes t (.guard t') → visible t' u → visible t u
  | step {t t'} : Exposes t (.step t') → visible t (.step t')
  | vis {t e k} : Exposes t (.vis e k) → visible t (.vis e k)
  | ret {t r} : Exposes t (.ret r) → visible t (.ret r)

end CTree
