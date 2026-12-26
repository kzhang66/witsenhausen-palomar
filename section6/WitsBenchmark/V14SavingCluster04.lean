/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingCertified
public import WitsBenchmark.V14SavingPureCheckT032_F
public import WitsBenchmark.V14SavingPureZRate18_F

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxRecDepth 64000
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem pickProof4 : GoodPick 55 22 600 pick4 :=
  new_pick (new_pick (new_pick (new_pick (new_pick (new_pick (new_pick (new_pick (first_pick (picked ⟨331,by decide⟩ ⟨60,by decide⟩ (by decide) (by decide +kernel) rfl go23)) (picked ⟨325,by decide⟩ ⟨61,by decide⟩ (by decide) (by decide +kernel) rfl go24)) (picked ⟨319,by decide⟩ ⟨62,by decide⟩ (by decide) (by decide +kernel) rfl go25)) (picked ⟨302,by decide⟩ ⟨65,by decide⟩ (by decide) (by decide +kernel) rfl go26)) (picked ⟨291,by decide⟩ ⟨67,by decide⟩ (by decide) (by decide +kernel) rfl go27)) (picked ⟨280,by decide⟩ ⟨69,by decide⟩ (by decide) (by decide +kernel) rfl go28)) (picked ⟨269,by decide⟩ ⟨71,by decide⟩ (by decide) (by decide +kernel) rfl go29)) (picked ⟨214,by decide⟩ ⟨81,by decide⟩ (by decide) (by decide +kernel) rfl go30)) (picked ⟨82,by decide⟩ ⟨105,by decide⟩ (by decide) (by decide +kernel) rfl go31)

theorem charge11 : Enforced 55 22 21 := enforce pickProof4 bill11 (by decide +kernel)

theorem charge12 : Enforced 55 22 22 := enforce pickProof4 bill12 (by decide +kernel)

theorem charge13 : Enforced 55 22 23 := enforce pickProof4 bill13 (by decide +kernel)

theorem charge14 : Enforced 55 22 24 := enforce pickProof4 bill14 (by decide +kernel)

theorem charge15 : Enforced 55 22 25 := enforce pickProof4 bill15 (by decide +kernel)

theorem charge16 : Enforced 55 22 26 := enforce pickProof4 bill16 (by decide +kernel)

theorem charge17 : Enforced 55 22 27 := enforce pickProof4 bill17 (by decide +kernel)

theorem charge18 : Enforced 55 22 28 := enforce pickProof4 bill18 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
