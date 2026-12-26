/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingCertified
public import WitsBenchmark.V14SavingPureCheckT066_F
public import WitsBenchmark.V14SavingPureZRate45_F

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxRecDepth 64000
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem pickProof9 : GoodPick 56 24 600 pick9 :=
  new_pick (new_pick (new_pick (new_pick (new_pick (new_pick (new_pick (new_pick (first_pick (picked ⟨334,by decide⟩ ⟨60,by decide⟩ (by decide) (by decide +kernel) rfl go57)) (picked ⟨328,by decide⟩ ⟨61,by decide⟩ (by decide) (by decide +kernel) rfl go58)) (picked ⟨322,by decide⟩ ⟨62,by decide⟩ (by decide) (by decide +kernel) rfl go59)) (picked ⟨316,by decide⟩ ⟨63,by decide⟩ (by decide) (by decide +kernel) rfl go60)) (picked ⟨310,by decide⟩ ⟨64,by decide⟩ (by decide) (by decide +kernel) rfl go61)) (picked ⟨304,by decide⟩ ⟨65,by decide⟩ (by decide) (by decide +kernel) rfl go62)) (picked ⟨287,by decide⟩ ⟨68,by decide⟩ (by decide) (by decide +kernel) rfl go63)) (picked ⟨175,by decide⟩ ⟨88,by decide⟩ (by decide) (by decide +kernel) rfl go64)) (picked ⟨119,by decide⟩ ⟨98,by decide⟩ (by decide) (by decide +kernel) rfl go65)

theorem charge42 : Enforced 56 24 22 := enforce pickProof9 bill42 (by decide +kernel)

theorem charge43 : Enforced 56 24 23 := enforce pickProof9 bill43 (by decide +kernel)

theorem charge44 : Enforced 56 24 24 := enforce pickProof9 bill44 (by decide +kernel)

theorem charge45 : Enforced 56 24 25 := enforce pickProof9 bill45 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
