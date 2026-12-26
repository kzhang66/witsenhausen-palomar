/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP81ArcLight
public import WitsBenchmark.CP81PureRows096By03W24
public meta import Lean.Elab.Command
public meta import WitsBenchmark.CP81ArcLight
public meta import WitsBenchmark.CP81PureRows096By03W24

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

theorem originalJ096N03 : paired cooling H K 4231 (Light.Packed.itemJ096N03) =
    (Light.Packed.massJ096N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ096N03

theorem originalJ099N03 : paired cooling H K 4231 (Light.Packed.itemJ099N03) =
    (Light.Packed.massJ099N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ099N03

theorem originalJ102N03 : paired cooling H K 4232 (Light.Packed.itemJ102N03) =
    (Light.Packed.massJ102N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ102N03

theorem originalJ105N03 : paired cooling H K 4234 (Light.Packed.itemJ105N03) =
    (Light.Packed.massJ105N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ105N03

theorem originalJ108N03 : paired cooling H K 4236 (Light.Packed.itemJ108N03) =
    (Light.Packed.massJ108N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ108N03

theorem originalJ111N03 : paired cooling H K 4239 (Light.Packed.itemJ111N03) =
    (Light.Packed.massJ111N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ111N03

theorem originalJ114N03 : paired cooling H K 4242 (Light.Packed.itemJ114N03) =
    (Light.Packed.massJ114N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ114N03

theorem originalJ117N03 : paired cooling H K 4245 (Light.Packed.itemJ117N03) =
    (Light.Packed.massJ117N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ117N03

elab "combinedLight96" : term =>
  return Wits.NatLit.split (((xs96 ++ xs108).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 4231)) 0)

noncomputable def lump96 : Nat := combinedLight96

theorem lumpValue96 : (((slide7 Light.Packed.massJ096N03 4231 + slide7 Light.Packed.massJ099N03 4231) + (slide7 Light.Packed.massJ102N03 4232 + slide7 Light.Packed.massJ105N03 4234)) + ((slide7 Light.Packed.massJ108N03 4236 + slide7 Light.Packed.massJ111N03 4239) + (slide7 Light.Packed.massJ114N03 4242 + slide7 Light.Packed.massJ117N03 4245))) = slide7 lump96 4231 := by decide +kernel

theorem completeGroup96 :
    ledger7 cooling H K ((xs96 ++ xs108).map Prod.fst) (slide7 lump96 4231) ∧
      ∀ p ∈ (xs96 ++ xs108).map second, passes7 cooling H K p := by
  rw [← lumpValue96]
  have assembled := (both (both (both (ticket originalJ096N03) (ticket originalJ099N03)) (both (ticket originalJ102N03) (ticket originalJ105N03))) (both (both (ticket originalJ108N03) (ticket originalJ111N03)) (both (ticket originalJ114N03) (ticket originalJ117N03))))
  exact assembled

end Wits.Gaussian.V14.Phase.Twin.Finish
