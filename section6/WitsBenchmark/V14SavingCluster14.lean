/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingCertified
public import WitsBenchmark.V14SavingPureCheckT103_F
public import WitsBenchmark.V14SavingPureZRate69_F

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxRecDepth 64000
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem pickProof14 : GoodPick 60 23 585 pick14 :=
  new_pick (new_pick (first_pick (picked ⟨330,by decide⟩ ⟨57,by decide⟩ (by decide) (by decide +kernel) rfl go100)) (picked ⟨317,by decide⟩ ⟨59,by decide⟩ (by decide) (by decide +kernel) rfl go101)) (picked ⟨59,by decide⟩ ⟨102,by decide⟩ (by decide) (by decide +kernel) rfl go102)

theorem charge67 : Enforced 60 23 20 := enforce pickProof14 bill67 (by decide +kernel)

theorem charge68 : Enforced 60 23 21 := enforce pickProof14 bill68 (by decide +kernel)

theorem charge69 : Enforced 60 23 22 := enforce pickProof14 bill69 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
