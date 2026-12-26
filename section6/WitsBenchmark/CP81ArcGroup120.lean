/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP81ArcLight
public import WitsBenchmark.CP81PureRows120By03W24
public meta import Lean.Elab.Command
public meta import WitsBenchmark.CP81ArcLight
public meta import WitsBenchmark.CP81PureRows120By03W24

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

theorem originalJ120N03 : paired cooling H K 4248 (Light.Packed.itemJ120N03) =
    (Light.Packed.massJ120N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ120N03

theorem originalJ123N03 : paired cooling H K 4251 (Light.Packed.itemJ123N03) =
    (Light.Packed.massJ123N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ123N03

theorem originalJ126N03 : paired cooling H K 4254 (Light.Packed.itemJ126N03) =
    (Light.Packed.massJ126N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ126N03

theorem originalJ129N03 : paired cooling H K 4257 (Light.Packed.itemJ129N03) =
    (Light.Packed.massJ129N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ129N03

theorem originalJ132N03 : paired cooling H K 4259 (Light.Packed.itemJ132N03) =
    (Light.Packed.massJ132N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ132N03

theorem originalJ135N03 : paired cooling H K 4261 (Light.Packed.itemJ135N03) =
    (Light.Packed.massJ135N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ135N03

theorem originalJ138N03 : paired cooling H K 4262 (Light.Packed.itemJ138N03) =
    (Light.Packed.massJ138N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ138N03

theorem originalJ141N03 : paired cooling H K 4263 (Light.Packed.itemJ141N03) =
    (Light.Packed.massJ141N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ141N03

elab "combinedLight120" : term =>
  return Wits.NatLit.split (((xs120 ++ xs132).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 4248)) 0)

noncomputable def lump120 : Nat := combinedLight120

theorem lumpValue120 : (((slide7 Light.Packed.massJ120N03 4248 + slide7 Light.Packed.massJ123N03 4251) + (slide7 Light.Packed.massJ126N03 4254 + slide7 Light.Packed.massJ129N03 4257)) + ((slide7 Light.Packed.massJ132N03 4259 + slide7 Light.Packed.massJ135N03 4261) + (slide7 Light.Packed.massJ138N03 4262 + slide7 Light.Packed.massJ141N03 4263))) = slide7 lump120 4248 := by decide +kernel

theorem completeGroup120 :
    ledger7 cooling H K ((xs120 ++ xs132).map Prod.fst) (slide7 lump120 4248) ∧
      ∀ p ∈ (xs120 ++ xs132).map second, passes7 cooling H K p := by
  rw [← lumpValue120]
  have assembled := (both (both (both (ticket originalJ120N03) (ticket originalJ123N03)) (both (ticket originalJ126N03) (ticket originalJ129N03))) (both (both (ticket originalJ132N03) (ticket originalJ135N03)) (both (ticket originalJ138N03) (ticket originalJ141N03))))
  exact assembled

end Wits.Gaussian.V14.Phase.Twin.Finish
