/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingCertified
public import WitsBenchmark.V14SavingPureCheckT116_F
public import WitsBenchmark.V14SavingPureZRate73_F

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxRecDepth 64000
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem pickProof16 : GoodPick 62 22 575 pick16 :=
  new_pick (new_pick (new_pick (new_pick (first_pick (picked ⟨330,by decide⟩ ⟨55,by decide⟩ (by decide) (by decide +kernel) rfl go111)) (picked ⟨323,by decide⟩ ⟨56,by decide⟩ (by decide) (by decide +kernel) rfl go112)) (picked ⟨304,by decide⟩ ⟨59,by decide⟩ (by decide) (by decide +kernel) rfl go113)) (picked ⟨285,by decide⟩ ⟨62,by decide⟩ (by decide) (by decide +kernel) rfl go114)) (picked ⟨254,by decide⟩ ⟨67,by decide⟩ (by decide) (by decide +kernel) rfl go115)

theorem charge71 : Enforced 62 22 18 := enforce pickProof16 bill71 (by decide +kernel)

theorem charge72 : Enforced 62 22 19 := enforce pickProof16 bill72 (by decide +kernel)

theorem charge73 : Enforced 62 22 20 := enforce pickProof16 bill73 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
