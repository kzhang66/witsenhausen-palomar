/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP81ArcLight
public import WitsBenchmark.CP81PureRows384By03W24
public meta import Lean.Elab.Command
public meta import WitsBenchmark.CP81ArcLight
public meta import WitsBenchmark.CP81PureRows384By03W24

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

theorem originalJ384N03 : paired cooling H K 9736 (Light.Packed.itemJ384N03) =
    (Light.Packed.massJ384N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ384N03

theorem originalJ387N03 : paired cooling H K 9736 (Light.Packed.itemJ387N03) =
    (Light.Packed.massJ387N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ387N03

theorem originalJ390N03 : paired cooling H K 9737 (Light.Packed.itemJ390N03) =
    (Light.Packed.massJ390N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ390N03

theorem originalJ393N03 : paired cooling H K 9739 (Light.Packed.itemJ393N03) =
    (Light.Packed.massJ393N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ393N03

theorem originalJ396N03 : paired cooling H K 9741 (Light.Packed.itemJ396N03) =
    (Light.Packed.massJ396N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ396N03

theorem originalJ399N03 : paired cooling H K 9743 (Light.Packed.itemJ399N03) =
    (Light.Packed.massJ399N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ399N03

theorem originalJ402N03 : paired cooling H K 9746 (Light.Packed.itemJ402N03) =
    (Light.Packed.massJ402N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ402N03

theorem originalJ405N03 : paired cooling H K 9749 (Light.Packed.itemJ405N03) =
    (Light.Packed.massJ405N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ405N03

elab "combinedLight384" : term =>
  return Wits.NatLit.split (((xs384 ++ xs396).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9736)) 0)

noncomputable def lump384 : Nat := combinedLight384

theorem lumpValue384 : (((slide7 Light.Packed.massJ384N03 9736 + slide7 Light.Packed.massJ387N03 9736) + (slide7 Light.Packed.massJ390N03 9737 + slide7 Light.Packed.massJ393N03 9739)) + ((slide7 Light.Packed.massJ396N03 9741 + slide7 Light.Packed.massJ399N03 9743) + (slide7 Light.Packed.massJ402N03 9746 + slide7 Light.Packed.massJ405N03 9749))) = slide7 lump384 9736 := by decide +kernel

theorem completeGroup384 :
    ledger7 cooling H K ((xs384 ++ xs396).map Prod.fst) (slide7 lump384 9736) ∧
      ∀ p ∈ (xs384 ++ xs396).map second, passes7 cooling H K p := by
  rw [← lumpValue384]
  have assembled := (both (both (both (ticket originalJ384N03) (ticket originalJ387N03)) (both (ticket originalJ390N03) (ticket originalJ393N03))) (both (both (ticket originalJ396N03) (ticket originalJ399N03)) (both (ticket originalJ402N03) (ticket originalJ405N03))))
  exact assembled

end Wits.Gaussian.V14.Phase.Twin.Finish
