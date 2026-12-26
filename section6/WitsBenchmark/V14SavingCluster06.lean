/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingCertified
public import WitsBenchmark.V14SavingPureCheckT044_F
public import WitsBenchmark.V14SavingPureZRate25_F

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxRecDepth 64000
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem pickProof6 : GoodPick 55 24 625 pick6 :=
  new_pick (new_pick (new_pick (first_pick (picked ⟨309,by decide⟩ ⟨65,by decide⟩ (by decide) (by decide +kernel) rfl go40)) (picked ⟨254,by decide⟩ ⟨75,by decide⟩ (by decide) (by decide +kernel) rfl go41)) (picked ⟨232,by decide⟩ ⟨79,by decide⟩ (by decide) (by decide +kernel) rfl go42)) (picked ⟨188,by decide⟩ ⟨87,by decide⟩ (by decide) (by decide +kernel) rfl go43)

theorem charge25 : Enforced 55 24 31 := enforce pickProof6 bill25 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
