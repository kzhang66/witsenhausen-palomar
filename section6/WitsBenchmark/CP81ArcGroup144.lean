/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP81ArcLight
public import WitsBenchmark.CP81PureRows144By03W24
public meta import Lean.Elab.Command
public meta import WitsBenchmark.CP81ArcLight
public meta import WitsBenchmark.CP81PureRows144By03W24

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

theorem originalJ144N03 : paired cooling H K 5186 (Light.Packed.itemJ144N03) =
    (Light.Packed.massJ144N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ144N03

theorem originalJ147N03 : paired cooling H K 5187 (Light.Packed.itemJ147N03) =
    (Light.Packed.massJ147N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ147N03

theorem originalJ150N03 : paired cooling H K 5188 (Light.Packed.itemJ150N03) =
    (Light.Packed.massJ150N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ150N03

theorem originalJ153N03 : paired cooling H K 5189 (Light.Packed.itemJ153N03) =
    (Light.Packed.massJ153N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ153N03

theorem originalJ156N03 : paired cooling H K 5192 (Light.Packed.itemJ156N03) =
    (Light.Packed.massJ156N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ156N03

theorem originalJ159N03 : paired cooling H K 5194 (Light.Packed.itemJ159N03) =
    (Light.Packed.massJ159N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ159N03

theorem originalJ162N03 : paired cooling H K 5197 (Light.Packed.itemJ162N03) =
    (Light.Packed.massJ162N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ162N03

theorem originalJ165N03 : paired cooling H K 5200 (Light.Packed.itemJ165N03) =
    (Light.Packed.massJ165N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ165N03

elab "combinedLight144" : term =>
  return Wits.NatLit.split (((xs144 ++ xs156).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5186)) 0)

noncomputable def lump144 : Nat := combinedLight144

theorem lumpValue144 : (((slide7 Light.Packed.massJ144N03 5186 + slide7 Light.Packed.massJ147N03 5187) + (slide7 Light.Packed.massJ150N03 5188 + slide7 Light.Packed.massJ153N03 5189)) + ((slide7 Light.Packed.massJ156N03 5192 + slide7 Light.Packed.massJ159N03 5194) + (slide7 Light.Packed.massJ162N03 5197 + slide7 Light.Packed.massJ165N03 5200))) = slide7 lump144 5186 := by decide +kernel

theorem completeGroup144 :
    ledger7 cooling H K ((xs144 ++ xs156).map Prod.fst) (slide7 lump144 5186) ∧
      ∀ p ∈ (xs144 ++ xs156).map second, passes7 cooling H K p := by
  rw [← lumpValue144]
  have assembled := (both (both (both (ticket originalJ144N03) (ticket originalJ147N03)) (both (ticket originalJ150N03) (ticket originalJ153N03))) (both (both (ticket originalJ156N03) (ticket originalJ159N03)) (both (ticket originalJ162N03) (ticket originalJ165N03))))
  exact assembled

end Wits.Gaussian.V14.Phase.Twin.Finish
