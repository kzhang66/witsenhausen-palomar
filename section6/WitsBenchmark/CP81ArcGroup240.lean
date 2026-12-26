/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP81ArcLight
public import WitsBenchmark.CP81PureRows240By03W24
public meta import Lean.Elab.Command
public meta import WitsBenchmark.CP81ArcLight
public meta import WitsBenchmark.CP81PureRows240By03W24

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

theorem originalJ240N03 : paired cooling H K 6984 (Light.Packed.itemJ240N03) =
    (Light.Packed.massJ240N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ240N03

theorem originalJ243N03 : paired cooling H K 6984 (Light.Packed.itemJ243N03) =
    (Light.Packed.massJ243N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ243N03

theorem originalJ246N03 : paired cooling H K 6985 (Light.Packed.itemJ246N03) =
    (Light.Packed.massJ246N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ246N03

theorem originalJ249N03 : paired cooling H K 6987 (Light.Packed.itemJ249N03) =
    (Light.Packed.massJ249N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ249N03

theorem originalJ252N03 : paired cooling H K 6989 (Light.Packed.itemJ252N03) =
    (Light.Packed.massJ252N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ252N03

theorem originalJ255N03 : paired cooling H K 6991 (Light.Packed.itemJ255N03) =
    (Light.Packed.massJ255N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ255N03

theorem originalJ258N03 : paired cooling H K 6994 (Light.Packed.itemJ258N03) =
    (Light.Packed.massJ258N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ258N03

theorem originalJ261N03 : paired cooling H K 6997 (Light.Packed.itemJ261N03) =
    (Light.Packed.massJ261N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ261N03

elab "combinedLight240" : term =>
  return Wits.NatLit.split (((xs240 ++ xs252).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6984)) 0)

noncomputable def lump240 : Nat := combinedLight240

theorem lumpValue240 : (((slide7 Light.Packed.massJ240N03 6984 + slide7 Light.Packed.massJ243N03 6984) + (slide7 Light.Packed.massJ246N03 6985 + slide7 Light.Packed.massJ249N03 6987)) + ((slide7 Light.Packed.massJ252N03 6989 + slide7 Light.Packed.massJ255N03 6991) + (slide7 Light.Packed.massJ258N03 6994 + slide7 Light.Packed.massJ261N03 6997))) = slide7 lump240 6984 := by decide +kernel

theorem completeGroup240 :
    ledger7 cooling H K ((xs240 ++ xs252).map Prod.fst) (slide7 lump240 6984) ∧
      ∀ p ∈ (xs240 ++ xs252).map second, passes7 cooling H K p := by
  rw [← lumpValue240]
  have assembled := (both (both (both (ticket originalJ240N03) (ticket originalJ243N03)) (both (ticket originalJ246N03) (ticket originalJ249N03))) (both (both (ticket originalJ252N03) (ticket originalJ255N03)) (both (ticket originalJ258N03) (ticket originalJ261N03))))
  exact assembled

end Wits.Gaussian.V14.Phase.Twin.Finish
