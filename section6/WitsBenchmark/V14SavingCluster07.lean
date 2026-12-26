/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingCertified
public import WitsBenchmark.V14SavingPureCheckT050_F
public import WitsBenchmark.V14SavingPureZRate34_F

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxRecDepth 64000
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem pickProof7 : GoodPick 56 22 595 pick7 :=
  new_pick (new_pick (new_pick (new_pick (new_pick (first_pick (picked ⟨332,by decide⟩ ⟨59,by decide⟩ (by decide) (by decide +kernel) rfl go44)) (picked ⟨326,by decide⟩ ⟨60,by decide⟩ (by decide) (by decide +kernel) rfl go45)) (picked ⟨320,by decide⟩ ⟨61,by decide⟩ (by decide) (by decide +kernel) rfl go46)) (picked ⟨303,by decide⟩ ⟨64,by decide⟩ (by decide) (by decide +kernel) rfl go47)) (picked ⟨297,by decide⟩ ⟨65,by decide⟩ (by decide) (by decide +kernel) rfl go48)) (picked ⟨280,by decide⟩ ⟨68,by decide⟩ (by decide) (by decide +kernel) rfl go49)

theorem charge26 : Enforced 56 22 20 := enforce pickProof7 bill26 (by decide +kernel)

theorem charge27 : Enforced 56 22 21 := enforce pickProof7 bill27 (by decide +kernel)

theorem charge28 : Enforced 56 22 22 := enforce pickProof7 bill28 (by decide +kernel)

theorem charge29 : Enforced 56 22 23 := enforce pickProof7 bill29 (by decide +kernel)

theorem charge30 : Enforced 56 22 24 := enforce pickProof7 bill30 (by decide +kernel)

theorem charge31 : Enforced 56 22 25 := enforce pickProof7 bill31 (by decide +kernel)

theorem charge32 : Enforced 56 22 26 := enforce pickProof7 bill32 (by decide +kernel)

theorem charge33 : Enforced 56 22 27 := enforce pickProof7 bill33 (by decide +kernel)

theorem charge34 : Enforced 56 22 28 := enforce pickProof7 bill34 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
