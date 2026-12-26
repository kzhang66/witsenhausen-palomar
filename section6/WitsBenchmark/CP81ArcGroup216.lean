/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP81ArcLight
public import WitsBenchmark.CP81PureRows216By03W24
public meta import Lean.Elab.Command
public meta import WitsBenchmark.CP81ArcLight
public meta import WitsBenchmark.CP81PureRows216By03W24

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

theorem originalJ216N03 : paired cooling H K 6113 (Light.Packed.itemJ216N03) =
    (Light.Packed.massJ216N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ216N03

theorem originalJ219N03 : paired cooling H K 6116 (Light.Packed.itemJ219N03) =
    (Light.Packed.massJ219N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ219N03

theorem originalJ222N03 : paired cooling H K 6119 (Light.Packed.itemJ222N03) =
    (Light.Packed.massJ222N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ222N03

theorem originalJ225N03 : paired cooling H K 6122 (Light.Packed.itemJ225N03) =
    (Light.Packed.massJ225N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ225N03

theorem originalJ228N03 : paired cooling H K 6124 (Light.Packed.itemJ228N03) =
    (Light.Packed.massJ228N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ228N03

theorem originalJ231N03 : paired cooling H K 6126 (Light.Packed.itemJ231N03) =
    (Light.Packed.massJ231N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ231N03

theorem originalJ234N03 : paired cooling H K 6127 (Light.Packed.itemJ234N03) =
    (Light.Packed.massJ234N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ234N03

theorem originalJ237N03 : paired cooling H K 6128 (Light.Packed.itemJ237N03) =
    (Light.Packed.massJ237N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ237N03

elab "combinedLight216" : term =>
  return Wits.NatLit.split (((xs216 ++ xs228).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6113)) 0)

noncomputable def lump216 : Nat := combinedLight216

theorem lumpValue216 : (((slide7 Light.Packed.massJ216N03 6113 + slide7 Light.Packed.massJ219N03 6116) + (slide7 Light.Packed.massJ222N03 6119 + slide7 Light.Packed.massJ225N03 6122)) + ((slide7 Light.Packed.massJ228N03 6124 + slide7 Light.Packed.massJ231N03 6126) + (slide7 Light.Packed.massJ234N03 6127 + slide7 Light.Packed.massJ237N03 6128))) = slide7 lump216 6113 := by decide +kernel

theorem completeGroup216 :
    ledger7 cooling H K ((xs216 ++ xs228).map Prod.fst) (slide7 lump216 6113) ∧
      ∀ p ∈ (xs216 ++ xs228).map second, passes7 cooling H K p := by
  rw [← lumpValue216]
  have assembled := (both (both (both (ticket originalJ216N03) (ticket originalJ219N03)) (both (ticket originalJ222N03) (ticket originalJ225N03))) (both (both (ticket originalJ228N03) (ticket originalJ231N03)) (both (ticket originalJ234N03) (ticket originalJ237N03))))
  exact assembled

end Wits.Gaussian.V14.Phase.Twin.Finish
