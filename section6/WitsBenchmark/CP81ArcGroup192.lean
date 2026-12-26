/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP81ArcLight
public import WitsBenchmark.CP81PureRows192By03W24
public meta import Lean.Elab.Command
public meta import WitsBenchmark.CP81ArcLight
public meta import WitsBenchmark.CP81PureRows192By03W24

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

theorem originalJ192N03 : paired cooling H K 6097 (Light.Packed.itemJ192N03) =
    (Light.Packed.massJ192N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ192N03

theorem originalJ195N03 : paired cooling H K 6097 (Light.Packed.itemJ195N03) =
    (Light.Packed.massJ195N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ195N03

theorem originalJ198N03 : paired cooling H K 6098 (Light.Packed.itemJ198N03) =
    (Light.Packed.massJ198N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ198N03

theorem originalJ201N03 : paired cooling H K 6100 (Light.Packed.itemJ201N03) =
    (Light.Packed.massJ201N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ201N03

theorem originalJ204N03 : paired cooling H K 6102 (Light.Packed.itemJ204N03) =
    (Light.Packed.massJ204N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ204N03

theorem originalJ207N03 : paired cooling H K 6105 (Light.Packed.itemJ207N03) =
    (Light.Packed.massJ207N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ207N03

theorem originalJ210N03 : paired cooling H K 6107 (Light.Packed.itemJ210N03) =
    (Light.Packed.massJ210N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ210N03

theorem originalJ213N03 : paired cooling H K 6110 (Light.Packed.itemJ213N03) =
    (Light.Packed.massJ213N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ213N03

elab "combinedLight192" : term =>
  return Wits.NatLit.split (((xs192 ++ xs204).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6097)) 0)

noncomputable def lump192 : Nat := combinedLight192

theorem lumpValue192 : (((slide7 Light.Packed.massJ192N03 6097 + slide7 Light.Packed.massJ195N03 6097) + (slide7 Light.Packed.massJ198N03 6098 + slide7 Light.Packed.massJ201N03 6100)) + ((slide7 Light.Packed.massJ204N03 6102 + slide7 Light.Packed.massJ207N03 6105) + (slide7 Light.Packed.massJ210N03 6107 + slide7 Light.Packed.massJ213N03 6110))) = slide7 lump192 6097 := by decide +kernel

theorem completeGroup192 :
    ledger7 cooling H K ((xs192 ++ xs204).map Prod.fst) (slide7 lump192 6097) ∧
      ∀ p ∈ (xs192 ++ xs204).map second, passes7 cooling H K p := by
  rw [← lumpValue192]
  have assembled := (both (both (both (ticket originalJ192N03) (ticket originalJ195N03)) (both (ticket originalJ198N03) (ticket originalJ201N03))) (both (both (ticket originalJ204N03) (ticket originalJ207N03)) (both (ticket originalJ210N03) (ticket originalJ213N03))))
  exact assembled

end Wits.Gaussian.V14.Phase.Twin.Finish
