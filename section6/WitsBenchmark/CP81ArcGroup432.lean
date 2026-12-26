/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP81ArcLight
public import WitsBenchmark.CP81PureRows432By03W24
public meta import Lean.Elab.Command
public meta import WitsBenchmark.CP81ArcLight
public meta import WitsBenchmark.CP81PureRows432By03W24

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

theorem originalJ432N03 : paired cooling H K 10752 (Light.Packed.itemJ432N03) =
    (Light.Packed.massJ432N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ432N03

theorem originalJ435N03 : paired cooling H K 10752 (Light.Packed.itemJ435N03) =
    (Light.Packed.massJ435N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ435N03

theorem originalJ438N03 : paired cooling H K 10754 (Light.Packed.itemJ438N03) =
    (Light.Packed.massJ438N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ438N03

theorem originalJ441N03 : paired cooling H K 10755 (Light.Packed.itemJ441N03) =
    (Light.Packed.massJ441N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ441N03

theorem originalJ444N03 : paired cooling H K 10757 (Light.Packed.itemJ444N03) =
    (Light.Packed.massJ444N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ444N03

theorem originalJ447N03 : paired cooling H K 10760 (Light.Packed.itemJ447N03) =
    (Light.Packed.massJ447N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ447N03

theorem originalJ450N03 : paired cooling H K 10763 (Light.Packed.itemJ450N03) =
    (Light.Packed.massJ450N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ450N03

theorem originalJ453N03 : paired cooling H K 10766 (Light.Packed.itemJ453N03) =
    (Light.Packed.massJ453N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ453N03

elab "combinedLight432" : term =>
  return Wits.NatLit.split (((xs432 ++ xs444).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10752)) 0)

noncomputable def lump432 : Nat := combinedLight432

theorem lumpValue432 : (((slide7 Light.Packed.massJ432N03 10752 + slide7 Light.Packed.massJ435N03 10752) + (slide7 Light.Packed.massJ438N03 10754 + slide7 Light.Packed.massJ441N03 10755)) + ((slide7 Light.Packed.massJ444N03 10757 + slide7 Light.Packed.massJ447N03 10760) + (slide7 Light.Packed.massJ450N03 10763 + slide7 Light.Packed.massJ453N03 10766))) = slide7 lump432 10752 := by decide +kernel

theorem completeGroup432 :
    ledger7 cooling H K ((xs432 ++ xs444).map Prod.fst) (slide7 lump432 10752) ∧
      ∀ p ∈ (xs432 ++ xs444).map second, passes7 cooling H K p := by
  rw [← lumpValue432]
  have assembled := (both (both (both (ticket originalJ432N03) (ticket originalJ435N03)) (both (ticket originalJ438N03) (ticket originalJ441N03))) (both (both (ticket originalJ444N03) (ticket originalJ447N03)) (both (ticket originalJ450N03) (ticket originalJ453N03))))
  exact assembled

end Wits.Gaussian.V14.Phase.Twin.Finish
