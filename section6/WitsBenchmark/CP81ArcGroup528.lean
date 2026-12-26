/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP81ArcLight
public import WitsBenchmark.CP81PureRows528By03W24
public meta import Lean.Elab.Command
public meta import WitsBenchmark.CP81ArcLight
public meta import WitsBenchmark.CP81PureRows528By03W24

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

theorem originalJ528N03 : paired cooling H K 13019 (Light.Packed.itemJ528N03) =
    (Light.Packed.massJ528N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ528N03

theorem originalJ531N03 : paired cooling H K 13020 (Light.Packed.itemJ531N03) =
    (Light.Packed.massJ531N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ531N03

theorem originalJ534N03 : paired cooling H K 13020 (Light.Packed.itemJ534N03) =
    (Light.Packed.massJ534N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ534N03

theorem originalJ537N03 : paired cooling H K 13021 (Light.Packed.itemJ537N03) =
    (Light.Packed.massJ537N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ537N03

theorem originalJ540N03 : paired cooling H K 13022 (Light.Packed.itemJ540N03) =
    (Light.Packed.massJ540N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ540N03

theorem originalJ543N03 : paired cooling H K 13023 (Light.Packed.itemJ543N03) =
    (Light.Packed.massJ543N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ543N03

theorem originalJ546N03 : paired cooling H K 13024 (Light.Packed.itemJ546N03) =
    (Light.Packed.massJ546N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ546N03

theorem originalJ549N03 : paired cooling H K 13025 (Light.Packed.itemJ549N03) =
    (Light.Packed.massJ549N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ549N03

elab "combinedLight528" : term =>
  return Wits.NatLit.split (((xs528 ++ xs540).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 13019)) 0)

noncomputable def lump528 : Nat := combinedLight528

theorem lumpValue528 : (((slide7 Light.Packed.massJ528N03 13019 + slide7 Light.Packed.massJ531N03 13020) + (slide7 Light.Packed.massJ534N03 13020 + slide7 Light.Packed.massJ537N03 13021)) + ((slide7 Light.Packed.massJ540N03 13022 + slide7 Light.Packed.massJ543N03 13023) + (slide7 Light.Packed.massJ546N03 13024 + slide7 Light.Packed.massJ549N03 13025))) = slide7 lump528 13019 := by decide +kernel

theorem completeGroup528 :
    ledger7 cooling H K ((xs528 ++ xs540).map Prod.fst) (slide7 lump528 13019) ∧
      ∀ p ∈ (xs528 ++ xs540).map second, passes7 cooling H K p := by
  rw [← lumpValue528]
  have assembled := (both (both (both (ticket originalJ528N03) (ticket originalJ531N03)) (both (ticket originalJ534N03) (ticket originalJ537N03))) (both (both (ticket originalJ540N03) (ticket originalJ543N03)) (both (ticket originalJ546N03) (ticket originalJ549N03))))
  exact assembled

end Wits.Gaussian.V14.Phase.Twin.Finish
