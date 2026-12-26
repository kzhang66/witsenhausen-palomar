/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP81ArcLight
public import WitsBenchmark.CP81PureRows504By03W24
public meta import Lean.Elab.Command
public meta import WitsBenchmark.CP81ArcLight
public meta import WitsBenchmark.CP81PureRows504By03W24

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

theorem originalJ504N03 : paired cooling H K 11861 (Light.Packed.itemJ504N03) =
    (Light.Packed.massJ504N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ504N03

theorem originalJ507N03 : paired cooling H K 11864 (Light.Packed.itemJ507N03) =
    (Light.Packed.massJ507N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ507N03

theorem originalJ510N03 : paired cooling H K 11867 (Light.Packed.itemJ510N03) =
    (Light.Packed.massJ510N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ510N03

theorem originalJ513N03 : paired cooling H K 11870 (Light.Packed.itemJ513N03) =
    (Light.Packed.massJ513N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ513N03

theorem originalJ516N03 : paired cooling H K 11873 (Light.Packed.itemJ516N03) =
    (Light.Packed.massJ516N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ516N03

theorem originalJ519N03 : paired cooling H K 11875 (Light.Packed.itemJ519N03) =
    (Light.Packed.massJ519N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ519N03

theorem originalJ522N03 : paired cooling H K 11877 (Light.Packed.itemJ522N03) =
    (Light.Packed.massJ522N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ522N03

theorem originalJ525N03 : paired cooling H K 11878 (Light.Packed.itemJ525N03) =
    (Light.Packed.massJ525N03,true) := by
  rw [←light_pair]
  exact Light.Packed.okJ525N03

elab "combinedLight504" : term =>
  return Wits.NatLit.split (((xs504 ++ xs516).map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 11861)) 0)

noncomputable def lump504 : Nat := combinedLight504

theorem lumpValue504 : (((slide7 Light.Packed.massJ504N03 11861 + slide7 Light.Packed.massJ507N03 11864) + (slide7 Light.Packed.massJ510N03 11867 + slide7 Light.Packed.massJ513N03 11870)) + ((slide7 Light.Packed.massJ516N03 11873 + slide7 Light.Packed.massJ519N03 11875) + (slide7 Light.Packed.massJ522N03 11877 + slide7 Light.Packed.massJ525N03 11878))) = slide7 lump504 11861 := by decide +kernel

theorem completeGroup504 :
    ledger7 cooling H K ((xs504 ++ xs516).map Prod.fst) (slide7 lump504 11861) ∧
      ∀ p ∈ (xs504 ++ xs516).map second, passes7 cooling H K p := by
  rw [← lumpValue504]
  have assembled := (both (both (both (ticket originalJ504N03) (ticket originalJ507N03)) (both (ticket originalJ510N03) (ticket originalJ513N03))) (both (both (ticket originalJ516N03) (ticket originalJ519N03)) (both (ticket originalJ522N03) (ticket originalJ525N03))))
  exact assembled

end Wits.Gaussian.V14.Phase.Twin.Finish
