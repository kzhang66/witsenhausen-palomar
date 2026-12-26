/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingCertified
public import WitsBenchmark.V14SavingPureCheckT111_F
public import WitsBenchmark.V14SavingPureZRate70_F

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxRecDepth 64000
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem pickProof15 : GoodPick 60 24 590 pick15 :=
  new_pick (new_pick (new_pick (new_pick (new_pick (new_pick (new_pick (first_pick (picked ⟨327,by decide⟩ ⟨58,by decide⟩ (by decide) (by decide +kernel) rfl go103)) (picked ⟨315,by decide⟩ ⟨60,by decide⟩ (by decide) (by decide +kernel) rfl go104)) (picked ⟨309,by decide⟩ ⟨61,by decide⟩ (by decide) (by decide +kernel) rfl go105)) (picked ⟨278,by decide⟩ ⟨66,by decide⟩ (by decide) (by decide +kernel) rfl go106)) (picked ⟨254,by decide⟩ ⟨70,by decide⟩ (by decide) (by decide +kernel) rfl go107)) (picked ⟨218,by decide⟩ ⟨76,by decide⟩ (by decide) (by decide +kernel) rfl go108)) (picked ⟨194,by decide⟩ ⟨80,by decide⟩ (by decide) (by decide +kernel) rfl go109)) (picked ⟨164,by decide⟩ ⟨85,by decide⟩ (by decide) (by decide +kernel) rfl go110)

theorem charge70 : Enforced 60 24 21 := enforce pickProof15 bill70 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
