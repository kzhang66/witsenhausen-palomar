/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP81ArcLight
public import WitsBenchmark.CP81PureRows408By03W24
public meta import Lean.Elab.Command
public meta import WitsBenchmark.CP81ArcLight
public meta import WitsBenchmark.CP81PureRows408By03W24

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

theorem originalJ408N03 : paired cooling H K 9752 (Light.Packed.itemJ408N03) =
    (Light.Packed.massJ408N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ408N03

theorem originalJ411N03 : paired cooling H K 9755 (Light.Packed.itemJ411N03) =
    (Light.Packed.massJ411N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ411N03

theorem originalJ414N03 : paired cooling H K 9758 (Light.Packed.itemJ414N03) =
    (Light.Packed.massJ414N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ414N03

theorem originalJ417N03 : paired cooling H K 9761 (Light.Packed.itemJ417N03) =
    (Light.Packed.massJ417N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ417N03

theorem originalJ420N03 : paired cooling H K 9764 (Light.Packed.itemJ420N03) =
    (Light.Packed.massJ420N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ420N03

theorem originalJ423N03 : paired cooling H K 9766 (Light.Packed.itemJ423N03) =
    (Light.Packed.massJ423N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ423N03

theorem originalJ426N03 : paired cooling H K 9767 (Light.Packed.itemJ426N03) =
    (Light.Packed.massJ426N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ426N03

theorem originalJ429N03 : paired cooling H K 9768 (Light.Packed.itemJ429N03) =
    (Light.Packed.massJ429N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ429N03

elab "combinedLight408" : term =>
  return Wits.NatLit.split (((xs408 ++ xs420).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9752)) 0)

noncomputable def lump408 : Nat := combinedLight408

theorem lumpValue408 : (((slide7 Light.Packed.massJ408N03 9752 + slide7 Light.Packed.massJ411N03 9755) + (slide7 Light.Packed.massJ414N03 9758 + slide7 Light.Packed.massJ417N03 9761)) + ((slide7 Light.Packed.massJ420N03 9764 + slide7 Light.Packed.massJ423N03 9766) + (slide7 Light.Packed.massJ426N03 9767 + slide7 Light.Packed.massJ429N03 9768))) = slide7 lump408 9752 := by decide +kernel

theorem completeGroup408 :
    ledger7 cooling H K ((xs408 ++ xs420).map Prod.fst) (slide7 lump408 9752) ∧
      ∀ p ∈ (xs408 ++ xs420).map second, passes7 cooling H K p := by
  rw [← lumpValue408]
  have assembled := (both (both (both (ticket originalJ408N03) (ticket originalJ411N03)) (both (ticket originalJ414N03) (ticket originalJ417N03))) (both (both (ticket originalJ420N03) (ticket originalJ423N03)) (both (ticket originalJ426N03) (ticket originalJ429N03))))
  exact assembled

end Wits.Gaussian.V14.Phase.Twin.Finish
