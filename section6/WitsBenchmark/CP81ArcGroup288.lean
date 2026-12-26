/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP81ArcLight
public import WitsBenchmark.CP81PureRows288By03W24
public meta import Lean.Elab.Command
public meta import WitsBenchmark.CP81ArcLight
public meta import WitsBenchmark.CP81PureRows288By03W24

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

theorem originalJ288N03 : paired cooling H K 7870 (Light.Packed.itemJ288N03) =
    (Light.Packed.massJ288N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ288N03

theorem originalJ291N03 : paired cooling H K 7871 (Light.Packed.itemJ291N03) =
    (Light.Packed.massJ291N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ291N03

theorem originalJ294N03 : paired cooling H K 7872 (Light.Packed.itemJ294N03) =
    (Light.Packed.massJ294N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ294N03

theorem originalJ297N03 : paired cooling H K 7873 (Light.Packed.itemJ297N03) =
    (Light.Packed.massJ297N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ297N03

theorem originalJ300N03 : paired cooling H K 7875 (Light.Packed.itemJ300N03) =
    (Light.Packed.massJ300N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ300N03

theorem originalJ303N03 : paired cooling H K 7878 (Light.Packed.itemJ303N03) =
    (Light.Packed.massJ303N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ303N03

theorem originalJ306N03 : paired cooling H K 7881 (Light.Packed.itemJ306N03) =
    (Light.Packed.massJ306N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ306N03

theorem originalJ309N03 : paired cooling H K 7884 (Light.Packed.itemJ309N03) =
    (Light.Packed.massJ309N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ309N03

elab "combinedLight288" : term =>
  return Wits.NatLit.split (((xs288 ++ xs300).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7870)) 0)

noncomputable def lump288 : Nat := combinedLight288

theorem lumpValue288 : (((slide7 Light.Packed.massJ288N03 7870 + slide7 Light.Packed.massJ291N03 7871) + (slide7 Light.Packed.massJ294N03 7872 + slide7 Light.Packed.massJ297N03 7873)) + ((slide7 Light.Packed.massJ300N03 7875 + slide7 Light.Packed.massJ303N03 7878) + (slide7 Light.Packed.massJ306N03 7881 + slide7 Light.Packed.massJ309N03 7884))) = slide7 lump288 7870 := by decide +kernel

theorem completeGroup288 :
    ledger7 cooling H K ((xs288 ++ xs300).map Prod.fst) (slide7 lump288 7870) ∧
      ∀ p ∈ (xs288 ++ xs300).map second, passes7 cooling H K p := by
  rw [← lumpValue288]
  have assembled := (both (both (both (ticket originalJ288N03) (ticket originalJ291N03)) (both (ticket originalJ294N03) (ticket originalJ297N03))) (both (both (ticket originalJ300N03) (ticket originalJ303N03)) (both (ticket originalJ306N03) (ticket originalJ309N03))))
  exact assembled

end Wits.Gaussian.V14.Phase.Twin.Finish
