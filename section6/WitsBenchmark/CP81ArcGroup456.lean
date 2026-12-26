/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP81ArcLight
public import WitsBenchmark.CP81PureRows456By03W24
public meta import Lean.Elab.Command
public meta import WitsBenchmark.CP81ArcLight
public meta import WitsBenchmark.CP81PureRows456By03W24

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

theorem originalJ456N03 : paired cooling H K 10769 (Light.Packed.itemJ456N03) =
    (Light.Packed.massJ456N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ456N03

theorem originalJ459N03 : paired cooling H K 10772 (Light.Packed.itemJ459N03) =
    (Light.Packed.massJ459N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ459N03

theorem originalJ462N03 : paired cooling H K 10775 (Light.Packed.itemJ462N03) =
    (Light.Packed.massJ462N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ462N03

theorem originalJ465N03 : paired cooling H K 10778 (Light.Packed.itemJ465N03) =
    (Light.Packed.massJ465N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ465N03

theorem originalJ468N03 : paired cooling H K 10781 (Light.Packed.itemJ468N03) =
    (Light.Packed.massJ468N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ468N03

theorem originalJ471N03 : paired cooling H K 10783 (Light.Packed.itemJ471N03) =
    (Light.Packed.massJ471N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ471N03

theorem originalJ474N03 : paired cooling H K 10784 (Light.Packed.itemJ474N03) =
    (Light.Packed.massJ474N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ474N03

theorem originalJ477N03 : paired cooling H K 10785 (Light.Packed.itemJ477N03) =
    (Light.Packed.massJ477N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ477N03

elab "combinedLight456" : term =>
  return Wits.NatLit.split (((xs456 ++ xs468).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10769)) 0)

noncomputable def lump456 : Nat := combinedLight456

theorem lumpValue456 : (((slide7 Light.Packed.massJ456N03 10769 + slide7 Light.Packed.massJ459N03 10772) + (slide7 Light.Packed.massJ462N03 10775 + slide7 Light.Packed.massJ465N03 10778)) + ((slide7 Light.Packed.massJ468N03 10781 + slide7 Light.Packed.massJ471N03 10783) + (slide7 Light.Packed.massJ474N03 10784 + slide7 Light.Packed.massJ477N03 10785))) = slide7 lump456 10769 := by decide +kernel

theorem completeGroup456 :
    ledger7 cooling H K ((xs456 ++ xs468).map Prod.fst) (slide7 lump456 10769) ∧
      ∀ p ∈ (xs456 ++ xs468).map second, passes7 cooling H K p := by
  rw [← lumpValue456]
  have assembled := (both (both (both (ticket originalJ456N03) (ticket originalJ459N03)) (both (ticket originalJ462N03) (ticket originalJ465N03))) (both (both (ticket originalJ468N03) (ticket originalJ471N03)) (both (ticket originalJ474N03) (ticket originalJ477N03))))
  exact assembled

end Wits.Gaussian.V14.Phase.Twin.Finish
