/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP81ArcLight
public import WitsBenchmark.CP81PureRows552By03W24
public meta import Lean.Elab.Command
public meta import WitsBenchmark.CP81ArcLight
public meta import WitsBenchmark.CP81PureRows552By03W24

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

theorem originalJ552N03 : paired cooling H K 13026 (Light.Packed.itemJ552N03) =
    (Light.Packed.massJ552N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ552N03

theorem originalJ555N03 : paired cooling H K 13028 (Light.Packed.itemJ555N03) =
    (Light.Packed.massJ555N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ555N03

theorem originalJ558N03 : paired cooling H K 13029 (Light.Packed.itemJ558N03) =
    (Light.Packed.massJ558N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ558N03

theorem originalJ561N03 : paired cooling H K 13030 (Light.Packed.itemJ561N03) =
    (Light.Packed.massJ561N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ561N03

theorem originalJ564N03 : paired cooling H K 13031 (Light.Packed.itemJ564N03) =
    (Light.Packed.massJ564N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ564N03

theorem originalJ567N03 : paired cooling H K 13032 (Light.Packed.itemJ567N03) =
    (Light.Packed.massJ567N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ567N03

theorem originalJ570N03 : paired cooling H K 13033 (Light.Packed.itemJ570N03) =
    (Light.Packed.massJ570N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ570N03

theorem originalJ573N03 : paired cooling H K 13033 (Light.Packed.itemJ573N03) =
    (Light.Packed.massJ573N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ573N03

elab "combinedLight552" : term =>
  return Wits.NatLit.split (((xs552 ++ xs564).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 13026)) 0)

noncomputable def lump552 : Nat := combinedLight552

theorem lumpValue552 : (((slide7 Light.Packed.massJ552N03 13026 + slide7 Light.Packed.massJ555N03 13028) + (slide7 Light.Packed.massJ558N03 13029 + slide7 Light.Packed.massJ561N03 13030)) + ((slide7 Light.Packed.massJ564N03 13031 + slide7 Light.Packed.massJ567N03 13032) + (slide7 Light.Packed.massJ570N03 13033 + slide7 Light.Packed.massJ573N03 13033))) = slide7 lump552 13026 := by decide +kernel

theorem completeGroup552 :
    ledger7 cooling H K ((xs552 ++ xs564).map Prod.fst) (slide7 lump552 13026) ∧
      ∀ p ∈ (xs552 ++ xs564).map second, passes7 cooling H K p := by
  rw [← lumpValue552]
  have assembled := (both (both (both (ticket originalJ552N03) (ticket originalJ555N03)) (both (ticket originalJ558N03) (ticket originalJ561N03))) (both (both (ticket originalJ564N03) (ticket originalJ567N03)) (both (ticket originalJ570N03) (ticket originalJ573N03))))
  exact assembled

end Wits.Gaussian.V14.Phase.Twin.Finish
