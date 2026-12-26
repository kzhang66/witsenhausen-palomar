/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP81ArcLight
public import WitsBenchmark.CP81PureRows312By03W24
public meta import Lean.Elab.Command
public meta import WitsBenchmark.CP81ArcLight
public meta import WitsBenchmark.CP81PureRows312By03W24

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

theorem originalJ312N03 : paired cooling H K 7887 (Light.Packed.itemJ312N03) =
    (Light.Packed.massJ312N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ312N03

theorem originalJ315N03 : paired cooling H K 7890 (Light.Packed.itemJ315N03) =
    (Light.Packed.massJ315N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ315N03

theorem originalJ318N03 : paired cooling H K 7893 (Light.Packed.itemJ318N03) =
    (Light.Packed.massJ318N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ318N03

theorem originalJ321N03 : paired cooling H K 7895 (Light.Packed.itemJ321N03) =
    (Light.Packed.massJ321N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ321N03

theorem originalJ324N03 : paired cooling H K 7898 (Light.Packed.itemJ324N03) =
    (Light.Packed.massJ324N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ324N03

theorem originalJ327N03 : paired cooling H K 7900 (Light.Packed.itemJ327N03) =
    (Light.Packed.massJ327N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ327N03

theorem originalJ330N03 : paired cooling H K 7901 (Light.Packed.itemJ330N03) =
    (Light.Packed.massJ330N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ330N03

theorem originalJ333N03 : paired cooling H K 7902 (Light.Packed.itemJ333N03) =
    (Light.Packed.massJ333N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ333N03

elab "combinedLight312" : term =>
  return Wits.NatLit.split (((xs312 ++ xs324).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7887)) 0)

noncomputable def lump312 : Nat := combinedLight312

theorem lumpValue312 : (((slide7 Light.Packed.massJ312N03 7887 + slide7 Light.Packed.massJ315N03 7890) + (slide7 Light.Packed.massJ318N03 7893 + slide7 Light.Packed.massJ321N03 7895)) + ((slide7 Light.Packed.massJ324N03 7898 + slide7 Light.Packed.massJ327N03 7900) + (slide7 Light.Packed.massJ330N03 7901 + slide7 Light.Packed.massJ333N03 7902))) = slide7 lump312 7887 := by decide +kernel

theorem completeGroup312 :
    ledger7 cooling H K ((xs312 ++ xs324).map Prod.fst) (slide7 lump312 7887) ∧
      ∀ p ∈ (xs312 ++ xs324).map second, passes7 cooling H K p := by
  rw [← lumpValue312]
  have assembled := (both (both (both (ticket originalJ312N03) (ticket originalJ315N03)) (both (ticket originalJ318N03) (ticket originalJ321N03))) (both (both (ticket originalJ324N03) (ticket originalJ327N03)) (both (ticket originalJ330N03) (ticket originalJ333N03))))
  exact assembled

end Wits.Gaussian.V14.Phase.Twin.Finish
