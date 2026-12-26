/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingCertified
public import WitsBenchmark.V14SavingPureCheckT018_F
public import WitsBenchmark.V14SavingPureZRate09_F

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxRecDepth 64000
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem pickProof2 : GoodPick 54 23 615 pick2 :=
  new_pick (new_pick (new_pick (new_pick (new_pick (first_pick (picked ⟨322,by decide⟩ ⟨63,by decide⟩ (by decide) (by decide +kernel) rfl go12)) (picked ⟨316,by decide⟩ ⟨64,by decide⟩ (by decide) (by decide +kernel) rfl go13)) (picked ⟨305,by decide⟩ ⟨66,by decide⟩ (by decide) (by decide +kernel) rfl go14)) (picked ⟨294,by decide⟩ ⟨68,by decide⟩ (by decide) (by decide +kernel) rfl go15)) (picked ⟨213,by decide⟩ ⟨83,by decide⟩ (by decide) (by decide +kernel) rfl go16)) (picked ⟨132,by decide⟩ ⟨98,by decide⟩ (by decide) (by decide +kernel) rfl go17)

theorem charge7 : Enforced 54 23 26 := enforce pickProof2 bill7 (by decide +kernel)

theorem charge8 : Enforced 54 23 27 := enforce pickProof2 bill8 (by decide +kernel)

theorem charge9 : Enforced 54 23 28 := enforce pickProof2 bill9 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
