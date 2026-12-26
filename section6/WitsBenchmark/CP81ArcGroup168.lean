/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP81ArcLight
public import WitsBenchmark.CP81PureRows168By03W24
public meta import Lean.Elab.Command
public meta import WitsBenchmark.CP81ArcLight
public meta import WitsBenchmark.CP81PureRows168By03W24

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

theorem originalJ168N03 : paired cooling H K 5203 (Light.Packed.itemJ168N03) =
    (Light.Packed.massJ168N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ168N03

theorem originalJ171N03 : paired cooling H K 5206 (Light.Packed.itemJ171N03) =
    (Light.Packed.massJ171N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ171N03

theorem originalJ174N03 : paired cooling H K 5209 (Light.Packed.itemJ174N03) =
    (Light.Packed.massJ174N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ174N03

theorem originalJ177N03 : paired cooling H K 5212 (Light.Packed.itemJ177N03) =
    (Light.Packed.massJ177N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ177N03

theorem originalJ180N03 : paired cooling H K 5214 (Light.Packed.itemJ180N03) =
    (Light.Packed.massJ180N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ180N03

theorem originalJ183N03 : paired cooling H K 5216 (Light.Packed.itemJ183N03) =
    (Light.Packed.massJ183N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ183N03

theorem originalJ186N03 : paired cooling H K 5217 (Light.Packed.itemJ186N03) =
    (Light.Packed.massJ186N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ186N03

theorem originalJ189N03 : paired cooling H K 5218 (Light.Packed.itemJ189N03) =
    (Light.Packed.massJ189N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ189N03

elab "combinedLight168" : term =>
  return Wits.NatLit.split (((xs168 ++ xs180).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5203)) 0)

noncomputable def lump168 : Nat := combinedLight168

theorem lumpValue168 : (((slide7 Light.Packed.massJ168N03 5203 + slide7 Light.Packed.massJ171N03 5206) + (slide7 Light.Packed.massJ174N03 5209 + slide7 Light.Packed.massJ177N03 5212)) + ((slide7 Light.Packed.massJ180N03 5214 + slide7 Light.Packed.massJ183N03 5216) + (slide7 Light.Packed.massJ186N03 5217 + slide7 Light.Packed.massJ189N03 5218))) = slide7 lump168 5203 := by decide +kernel

theorem completeGroup168 :
    ledger7 cooling H K ((xs168 ++ xs180).map Prod.fst) (slide7 lump168 5203) ∧
      ∀ p ∈ (xs168 ++ xs180).map second, passes7 cooling H K p := by
  rw [← lumpValue168]
  have assembled := (both (both (both (ticket originalJ168N03) (ticket originalJ171N03)) (both (ticket originalJ174N03) (ticket originalJ177N03))) (both (both (ticket originalJ180N03) (ticket originalJ183N03)) (both (ticket originalJ186N03) (ticket originalJ189N03))))
  exact assembled

end Wits.Gaussian.V14.Phase.Twin.Finish
