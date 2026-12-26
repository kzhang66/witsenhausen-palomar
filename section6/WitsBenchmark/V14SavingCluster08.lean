/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingCertified
public import WitsBenchmark.V14SavingPureCheckT057_F
public import WitsBenchmark.V14SavingPureZRate41_F

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxRecDepth 64000
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem pickProof8 : GoodPick 56 23 600 pick8 :=
  new_pick (new_pick (new_pick (new_pick (new_pick (new_pick (first_pick (picked ⟨330,by decide⟩ ⟨60,by decide⟩ (by decide) (by decide +kernel) rfl go50)) (picked ⟨324,by decide⟩ ⟨61,by decide⟩ (by decide) (by decide +kernel) rfl go51)) (picked ⟨318,by decide⟩ ⟨62,by decide⟩ (by decide) (by decide +kernel) rfl go52)) (picked ⟨312,by decide⟩ ⟨63,by decide⟩ (by decide) (by decide +kernel) rfl go53)) (picked ⟨295,by decide⟩ ⟨66,by decide⟩ (by decide) (by decide +kernel) rfl go54)) (picked ⟨278,by decide⟩ ⟨69,by decide⟩ (by decide) (by decide +kernel) rfl go55)) (picked ⟨194,by decide⟩ ⟨84,by decide⟩ (by decide) (by decide +kernel) rfl go56)

theorem charge35 : Enforced 56 23 21 := enforce pickProof8 bill35 (by decide +kernel)

theorem charge36 : Enforced 56 23 22 := enforce pickProof8 bill36 (by decide +kernel)

theorem charge37 : Enforced 56 23 23 := enforce pickProof8 bill37 (by decide +kernel)

theorem charge38 : Enforced 56 23 24 := enforce pickProof8 bill38 (by decide +kernel)

theorem charge39 : Enforced 56 23 25 := enforce pickProof8 bill39 (by decide +kernel)

theorem charge40 : Enforced 56 23 26 := enforce pickProof8 bill40 (by decide +kernel)

theorem charge41 : Enforced 56 23 27 := enforce pickProof8 bill41 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
