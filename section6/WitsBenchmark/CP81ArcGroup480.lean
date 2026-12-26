/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP81ArcLight
public import WitsBenchmark.CP81PureRows480By03W24
public meta import Lean.Elab.Command
public meta import WitsBenchmark.CP81ArcLight
public meta import WitsBenchmark.CP81PureRows480By03W24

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

theorem originalJ480N03 : paired cooling H K 11843 (Light.Packed.itemJ480N03) =
    (Light.Packed.massJ480N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ480N03

theorem originalJ483N03 : paired cooling H K 11843 (Light.Packed.itemJ483N03) =
    (Light.Packed.massJ483N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ483N03

theorem originalJ486N03 : paired cooling H K 11845 (Light.Packed.itemJ486N03) =
    (Light.Packed.massJ486N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ486N03

theorem originalJ489N03 : paired cooling H K 11846 (Light.Packed.itemJ489N03) =
    (Light.Packed.massJ489N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ489N03

theorem originalJ492N03 : paired cooling H K 11848 (Light.Packed.itemJ492N03) =
    (Light.Packed.massJ492N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ492N03

theorem originalJ495N03 : paired cooling H K 11851 (Light.Packed.itemJ495N03) =
    (Light.Packed.massJ495N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ495N03

theorem originalJ498N03 : paired cooling H K 11854 (Light.Packed.itemJ498N03) =
    (Light.Packed.massJ498N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ498N03

theorem originalJ501N03 : paired cooling H K 11857 (Light.Packed.itemJ501N03) =
    (Light.Packed.massJ501N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ501N03

elab "combinedLight480" : term =>
  return Wits.NatLit.split (((xs480 ++ xs492).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 11843)) 0)

noncomputable def lump480 : Nat := combinedLight480

theorem lumpValue480 : (((slide7 Light.Packed.massJ480N03 11843 + slide7 Light.Packed.massJ483N03 11843) + (slide7 Light.Packed.massJ486N03 11845 + slide7 Light.Packed.massJ489N03 11846)) + ((slide7 Light.Packed.massJ492N03 11848 + slide7 Light.Packed.massJ495N03 11851) + (slide7 Light.Packed.massJ498N03 11854 + slide7 Light.Packed.massJ501N03 11857))) = slide7 lump480 11843 := by decide +kernel

theorem completeGroup480 :
    ledger7 cooling H K ((xs480 ++ xs492).map Prod.fst) (slide7 lump480 11843) ∧
      ∀ p ∈ (xs480 ++ xs492).map second, passes7 cooling H K p := by
  rw [← lumpValue480]
  have assembled := (both (both (both (ticket originalJ480N03) (ticket originalJ483N03)) (both (ticket originalJ486N03) (ticket originalJ489N03))) (both (both (ticket originalJ492N03) (ticket originalJ495N03)) (both (ticket originalJ498N03) (ticket originalJ501N03))))
  exact assembled

end Wits.Gaussian.V14.Phase.Twin.Finish
