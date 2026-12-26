/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP81ArcLight
public import WitsBenchmark.CP81PureRows264By03W24
public meta import Lean.Elab.Command
public meta import WitsBenchmark.CP81ArcLight
public meta import WitsBenchmark.CP81PureRows264By03W24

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

theorem originalJ264N03 : paired cooling H K 7000 (Light.Packed.itemJ264N03) =
    (Light.Packed.massJ264N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ264N03

theorem originalJ267N03 : paired cooling H K 7003 (Light.Packed.itemJ267N03) =
    (Light.Packed.massJ267N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ267N03

theorem originalJ270N03 : paired cooling H K 7006 (Light.Packed.itemJ270N03) =
    (Light.Packed.massJ270N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ270N03

theorem originalJ273N03 : paired cooling H K 7009 (Light.Packed.itemJ273N03) =
    (Light.Packed.massJ273N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ273N03

theorem originalJ276N03 : paired cooling H K 7011 (Light.Packed.itemJ276N03) =
    (Light.Packed.massJ276N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ276N03

theorem originalJ279N03 : paired cooling H K 7013 (Light.Packed.itemJ279N03) =
    (Light.Packed.massJ279N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ279N03

theorem originalJ282N03 : paired cooling H K 7014 (Light.Packed.itemJ282N03) =
    (Light.Packed.massJ282N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ282N03

theorem originalJ285N03 : paired cooling H K 7015 (Light.Packed.itemJ285N03) =
    (Light.Packed.massJ285N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ285N03

elab "combinedLight264" : term =>
  return Wits.NatLit.split (((xs264 ++ xs276).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7000)) 0)

noncomputable def lump264 : Nat := combinedLight264

theorem lumpValue264 : (((slide7 Light.Packed.massJ264N03 7000 + slide7 Light.Packed.massJ267N03 7003) + (slide7 Light.Packed.massJ270N03 7006 + slide7 Light.Packed.massJ273N03 7009)) + ((slide7 Light.Packed.massJ276N03 7011 + slide7 Light.Packed.massJ279N03 7013) + (slide7 Light.Packed.massJ282N03 7014 + slide7 Light.Packed.massJ285N03 7015))) = slide7 lump264 7000 := by decide +kernel

theorem completeGroup264 :
    ledger7 cooling H K ((xs264 ++ xs276).map Prod.fst) (slide7 lump264 7000) ∧
      ∀ p ∈ (xs264 ++ xs276).map second, passes7 cooling H K p := by
  rw [← lumpValue264]
  have assembled := (both (both (both (ticket originalJ264N03) (ticket originalJ267N03)) (both (ticket originalJ270N03) (ticket originalJ273N03))) (both (both (ticket originalJ276N03) (ticket originalJ279N03)) (both (ticket originalJ282N03) (ticket originalJ285N03))))
  exact assembled

end Wits.Gaussian.V14.Phase.Twin.Finish
