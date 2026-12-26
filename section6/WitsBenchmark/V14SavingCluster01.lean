/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingCertified
public import WitsBenchmark.V14SavingPureCheckT012_F
public import WitsBenchmark.V14SavingPureZRate06_F

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxRecDepth 64000
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem pickProof1 : GoodPick 54 22 610 pick1 :=
  new_pick (new_pick (new_pick (new_pick (new_pick (new_pick (first_pick (picked ⟨324,by decide⟩ ⟨62,by decide⟩ (by decide) (by decide +kernel) rfl go05)) (picked ⟨318,by decide⟩ ⟨63,by decide⟩ (by decide) (by decide +kernel) rfl go06)) (picked ⟨307,by decide⟩ ⟨65,by decide⟩ (by decide) (by decide +kernel) rfl go07)) (picked ⟨296,by decide⟩ ⟨67,by decide⟩ (by decide) (by decide +kernel) rfl go08)) (picked ⟨285,by decide⟩ ⟨69,by decide⟩ (by decide) (by decide +kernel) rfl go09)) (picked ⟨258,by decide⟩ ⟨74,by decide⟩ (by decide) (by decide +kernel) rfl go10)) (picked ⟨204,by decide⟩ ⟨84,by decide⟩ (by decide) (by decide +kernel) rfl go11)

theorem charge2 : Enforced 54 22 24 := enforce pickProof1 bill2 (by decide +kernel)

theorem charge3 : Enforced 54 22 25 := enforce pickProof1 bill3 (by decide +kernel)

theorem charge4 : Enforced 54 22 26 := enforce pickProof1 bill4 (by decide +kernel)

theorem charge5 : Enforced 54 22 27 := enforce pickProof1 bill5 (by decide +kernel)

theorem charge6 : Enforced 54 22 28 := enforce pickProof1 bill6 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
