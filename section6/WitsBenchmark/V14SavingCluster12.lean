/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingCertified
public import WitsBenchmark.V14SavingPureCheckT097_F
public import WitsBenchmark.V14SavingPureZRate61_F

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxRecDepth 64000
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem pickProof12 : GoodPick 58 24 595 pick12 :=
  new_pick (new_pick (new_pick (new_pick (new_pick (new_pick (new_pick (new_pick (new_pick (new_pick (first_pick (picked ⟨330,by decide⟩ ⟨59,by decide⟩ (by decide) (by decide +kernel) rfl go86)) (picked ⟨324,by decide⟩ ⟨60,by decide⟩ (by decide) (by decide +kernel) rfl go87)) (picked ⟨318,by decide⟩ ⟨61,by decide⟩ (by decide) (by decide +kernel) rfl go88)) (picked ⟨312,by decide⟩ ⟨62,by decide⟩ (by decide) (by decide +kernel) rfl go89)) (picked ⟨306,by decide⟩ ⟨63,by decide⟩ (by decide) (by decide +kernel) rfl go90)) (picked ⟨300,by decide⟩ ⟨64,by decide⟩ (by decide) (by decide +kernel) rfl go91)) (picked ⟨265,by decide⟩ ⟨70,by decide⟩ (by decide) (by decide +kernel) rfl go92)) (picked ⟨236,by decide⟩ ⟨75,by decide⟩ (by decide) (by decide +kernel) rfl go93)) (picked ⟨207,by decide⟩ ⟨80,by decide⟩ (by decide) (by decide +kernel) rfl go94)) (picked ⟨120,by decide⟩ ⟨95,by decide⟩ (by decide) (by decide +kernel) rfl go95)) (picked ⟨62,by decide⟩ ⟨105,by decide⟩ (by decide) (by decide +kernel) rfl go96)

theorem charge59 : Enforced 58 24 21 := enforce pickProof12 bill59 (by decide +kernel)

theorem charge60 : Enforced 58 24 22 := enforce pickProof12 bill60 (by decide +kernel)

theorem charge61 : Enforced 58 24 23 := enforce pickProof12 bill61 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
