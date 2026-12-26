/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingCertified
public import WitsBenchmark.V14SavingPureCheckT086_F
public import WitsBenchmark.V14SavingPureZRate58_F

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxRecDepth 64000
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem pickProof11 : GoodPick 58 23 590 pick11 :=
  new_pick (new_pick (new_pick (new_pick (new_pick (new_pick (new_pick (new_pick (new_pick (first_pick (picked ⟨333,by decide⟩ ⟨58,by decide⟩ (by decide) (by decide +kernel) rfl go76)) (picked ⟨327,by decide⟩ ⟨59,by decide⟩ (by decide) (by decide +kernel) rfl go77)) (picked ⟨321,by decide⟩ ⟨60,by decide⟩ (by decide) (by decide +kernel) rfl go78)) (picked ⟨315,by decide⟩ ⟨61,by decide⟩ (by decide) (by decide +kernel) rfl go79)) (picked ⟨309,by decide⟩ ⟨62,by decide⟩ (by decide) (by decide +kernel) rfl go80)) (picked ⟨303,by decide⟩ ⟨63,by decide⟩ (by decide) (by decide +kernel) rfl go81)) (picked ⟨297,by decide⟩ ⟨64,by decide⟩ (by decide) (by decide +kernel) rfl go82)) (picked ⟨291,by decide⟩ ⟨65,by decide⟩ (by decide) (by decide +kernel) rfl go83)) (picked ⟨285,by decide⟩ ⟨66,by decide⟩ (by decide) (by decide +kernel) rfl go84)) (picked ⟨279,by decide⟩ ⟨67,by decide⟩ (by decide) (by decide +kernel) rfl go85)

theorem charge54 : Enforced 58 23 20 := enforce pickProof11 bill54 (by decide +kernel)

theorem charge55 : Enforced 58 23 21 := enforce pickProof11 bill55 (by decide +kernel)

theorem charge56 : Enforced 58 23 22 := enforce pickProof11 bill56 (by decide +kernel)

theorem charge57 : Enforced 58 23 23 := enforce pickProof11 bill57 (by decide +kernel)

theorem charge58 : Enforced 58 23 24 := enforce pickProof11 bill58 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
