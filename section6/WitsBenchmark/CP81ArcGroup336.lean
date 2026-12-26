/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP81ArcLight
public import WitsBenchmark.CP81PureRows336By03W24
public meta import Lean.Elab.Command
public meta import WitsBenchmark.CP81ArcLight
public meta import WitsBenchmark.CP81PureRows336By03W24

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

theorem originalJ336N03 : paired cooling H K 8781 (Light.Packed.itemJ336N03) =
    (Light.Packed.massJ336N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ336N03

theorem originalJ339N03 : paired cooling H K 8781 (Light.Packed.itemJ339N03) =
    (Light.Packed.massJ339N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ339N03

theorem originalJ342N03 : paired cooling H K 8782 (Light.Packed.itemJ342N03) =
    (Light.Packed.massJ342N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ342N03

theorem originalJ345N03 : paired cooling H K 8784 (Light.Packed.itemJ345N03) =
    (Light.Packed.massJ345N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ345N03

theorem originalJ348N03 : paired cooling H K 8786 (Light.Packed.itemJ348N03) =
    (Light.Packed.massJ348N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ348N03

theorem originalJ351N03 : paired cooling H K 8788 (Light.Packed.itemJ351N03) =
    (Light.Packed.massJ351N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ351N03

theorem originalJ354N03 : paired cooling H K 8791 (Light.Packed.itemJ354N03) =
    (Light.Packed.massJ354N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ354N03

theorem originalJ357N03 : paired cooling H K 8794 (Light.Packed.itemJ357N03) =
    (Light.Packed.massJ357N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ357N03

elab "combinedLight336" : term =>
  return Wits.NatLit.split (((xs336 ++ xs348).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8781)) 0)

noncomputable def lump336 : Nat := combinedLight336

theorem lumpValue336 : (((slide7 Light.Packed.massJ336N03 8781 + slide7 Light.Packed.massJ339N03 8781) + (slide7 Light.Packed.massJ342N03 8782 + slide7 Light.Packed.massJ345N03 8784)) + ((slide7 Light.Packed.massJ348N03 8786 + slide7 Light.Packed.massJ351N03 8788) + (slide7 Light.Packed.massJ354N03 8791 + slide7 Light.Packed.massJ357N03 8794))) = slide7 lump336 8781 := by decide +kernel

theorem completeGroup336 :
    ledger7 cooling H K ((xs336 ++ xs348).map Prod.fst) (slide7 lump336 8781) ∧
      ∀ p ∈ (xs336 ++ xs348).map second, passes7 cooling H K p := by
  rw [← lumpValue336]
  have assembled := (both (both (both (ticket originalJ336N03) (ticket originalJ339N03)) (both (ticket originalJ342N03) (ticket originalJ345N03))) (both (both (ticket originalJ348N03) (ticket originalJ351N03)) (both (ticket originalJ354N03) (ticket originalJ357N03))))
  exact assembled

end Wits.Gaussian.V14.Phase.Twin.Finish
