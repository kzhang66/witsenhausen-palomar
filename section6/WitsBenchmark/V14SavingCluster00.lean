/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingCertified
public import WitsBenchmark.V14SavingPureCheckT005_F
public import WitsBenchmark.V14SavingPureZRate01_F

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxRecDepth 64000
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem pickProof0 : GoodPick 53 22 615 pick0 :=
  new_pick (new_pick (new_pick (new_pick (first_pick (picked ⟨323,by decide⟩ ⟨63,by decide⟩ (by decide) (by decide +kernel) rfl go00)) (picked ⟨312,by decide⟩ ⟨65,by decide⟩ (by decide) (by decide +kernel) rfl go01)) (picked ⟨301,by decide⟩ ⟨67,by decide⟩ (by decide) (by decide +kernel) rfl go02)) (picked ⟨285,by decide⟩ ⟨70,by decide⟩ (by decide) (by decide +kernel) rfl go03)) (picked ⟨232,by decide⟩ ⟨80,by decide⟩ (by decide) (by decide +kernel) rfl go04)

theorem charge0 : Enforced 53 22 26 := enforce pickProof0 bill0 (by decide +kernel)

theorem charge1 : Enforced 53 22 27 := enforce pickProof0 bill1 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
