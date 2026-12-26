/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingCertified
public import WitsBenchmark.V14SavingPureCheckT023_F
public import WitsBenchmark.V14SavingPureZRate10_F

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxRecDepth 64000
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem pickProof3 : GoodPick 54 24 625 pick3 :=
  new_pick (new_pick (new_pick (new_pick (first_pick (picked ⟨314,by decide⟩ ⟨65,by decide⟩ (by decide) (by decide +kernel) rfl go18)) (picked ⟨303,by decide⟩ ⟨67,by decide⟩ (by decide) (by decide +kernel) rfl go19)) (picked ⟨292,by decide⟩ ⟨69,by decide⟩ (by decide) (by decide +kernel) rfl go20)) (picked ⟨211,by decide⟩ ⟨84,by decide⟩ (by decide) (by decide +kernel) rfl go21)) (picked ⟨184,by decide⟩ ⟨89,by decide⟩ (by decide) (by decide +kernel) rfl go22)

theorem charge10 : Enforced 54 24 31 := enforce pickProof3 bill10 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
