/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingCertified
public import WitsBenchmark.V14SavingPureCheckT076_F
public import WitsBenchmark.V14SavingPureZRate53_F

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxRecDepth 64000
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem pickProof10 : GoodPick 58 22 585 pick10 :=
  new_pick (new_pick (new_pick (new_pick (new_pick (new_pick (new_pick (new_pick (new_pick (first_pick (picked ⟨335,by decide⟩ ⟨57,by decide⟩ (by decide) (by decide +kernel) rfl go66)) (picked ⟨329,by decide⟩ ⟨58,by decide⟩ (by decide) (by decide +kernel) rfl go67)) (picked ⟨323,by decide⟩ ⟨59,by decide⟩ (by decide) (by decide +kernel) rfl go68)) (picked ⟨317,by decide⟩ ⟨60,by decide⟩ (by decide) (by decide +kernel) rfl go69)) (picked ⟨311,by decide⟩ ⟨61,by decide⟩ (by decide) (by decide +kernel) rfl go70)) (picked ⟨305,by decide⟩ ⟨62,by decide⟩ (by decide) (by decide +kernel) rfl go71)) (picked ⟨299,by decide⟩ ⟨63,by decide⟩ (by decide) (by decide +kernel) rfl go72)) (picked ⟨293,by decide⟩ ⟨64,by decide⟩ (by decide) (by decide +kernel) rfl go73)) (picked ⟨287,by decide⟩ ⟨65,by decide⟩ (by decide) (by decide +kernel) rfl go74)) (picked ⟨229,by decide⟩ ⟨75,by decide⟩ (by decide) (by decide +kernel) rfl go75)

theorem charge46 : Enforced 58 22 19 := enforce pickProof10 bill46 (by decide +kernel)

theorem charge47 : Enforced 58 22 20 := enforce pickProof10 bill47 (by decide +kernel)

theorem charge48 : Enforced 58 22 21 := enforce pickProof10 bill48 (by decide +kernel)

theorem charge49 : Enforced 58 22 22 := enforce pickProof10 bill49 (by decide +kernel)

theorem charge50 : Enforced 58 22 23 := enforce pickProof10 bill50 (by decide +kernel)

theorem charge51 : Enforced 58 22 24 := enforce pickProof10 bill51 (by decide +kernel)

theorem charge52 : Enforced 58 22 25 := enforce pickProof10 bill52 (by decide +kernel)

theorem charge53 : Enforced 58 22 26 := enforce pickProof10 bill53 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
