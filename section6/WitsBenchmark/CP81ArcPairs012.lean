/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP81ArcPilot
public meta import Lean.Elab.Command
public meta import WitsBenchmark.CP81ArcPilot

public import WitsBenchmark.NatSplit
public meta import WitsBenchmark.NatSplit

@[expose] public section

namespace Wits.Gaussian.V14.Phase.Twin.Finish
open Wits.Gaussian.V14.Phase
set_option maxRecDepth 60000
set_option maxHeartbeats 600000000
set_option exponentiation.threshold 5000
set_option Elab.async false
set_option autoImplicit false
elab "arcMass12" : term =>
  return Wits.NatLit.split ((xs12.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 2113)) 0)

noncomputable def mass12 : Nat := arcMass12
theorem pair12 : paired cooling H K 2113 xs12 = (mass12,true) := by
  rw [← HM_eq]; decide +kernel

elab "arcMass24" : term =>
  return Wits.NatLit.split ((xs24.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 2132)) 0)

noncomputable def mass24 : Nat := arcMass24
theorem pair24 : paired cooling H K 2132 xs24 = (mass24,true) := by
  rw [← HM_eq]; decide +kernel

elab "arcMass36" : term =>
  return Wits.NatLit.split ((xs36.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 2149)) 0)

noncomputable def mass36 : Nat := arcMass36
theorem pair36 : paired cooling H K 2149 xs36 = (mass36,true) := by
  rw [← HM_eq]; decide +kernel

elab "arcMass48" : term =>
  return Wits.NatLit.split ((xs48.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 3213)) 0)

noncomputable def mass48 : Nat := arcMass48
theorem pair48 : paired cooling H K 3213 xs48 = (mass48,true) := by
  rw [← HM_eq]; decide +kernel

elab "arcMass60" : term =>
  return Wits.NatLit.split ((xs60.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 3219)) 0)

noncomputable def mass60 : Nat := arcMass60
theorem pair60 : paired cooling H K 3219 xs60 = (mass60,true) := by
  rw [← HM_eq]; decide +kernel

elab "arcMass72" : term =>
  return Wits.NatLit.split ((xs72.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 3231)) 0)

noncomputable def mass72 : Nat := arcMass72
theorem pair72 : paired cooling H K 3231 xs72 = (mass72,true) := by
  rw [← HM_eq]; decide +kernel

elab "arcMass84" : term =>
  return Wits.NatLit.split ((xs84.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 3243)) 0)

noncomputable def mass84 : Nat := arcMass84
theorem pair84 : paired cooling H K 3243 xs84 = (mass84,true) := by
  rw [← HM_eq]; decide +kernel


end Wits.Gaussian.V14.Phase.Twin.Finish
