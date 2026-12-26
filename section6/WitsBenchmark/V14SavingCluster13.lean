/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingCertified
public import WitsBenchmark.V14SavingPureCheckT100_F
public import WitsBenchmark.V14SavingPureZRate66_F

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxRecDepth 64000
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem pickProof13 : GoodPick 60 22 580 pick13 :=
  new_pick (new_pick (first_pick (picked ⟨332,by decide⟩ ⟨56,by decide⟩ (by decide) (by decide +kernel) rfl go97)) (picked ⟨307,by decide⟩ ⟨60,by decide⟩ (by decide) (by decide +kernel) rfl go98)) (picked ⟨229,by decide⟩ ⟨73,by decide⟩ (by decide) (by decide +kernel) rfl go99)

theorem charge62 : Enforced 60 22 18 := enforce pickProof13 bill62 (by decide +kernel)

theorem charge63 : Enforced 60 22 19 := enforce pickProof13 bill63 (by decide +kernel)

theorem charge64 : Enforced 60 22 20 := enforce pickProof13 bill64 (by decide +kernel)

theorem charge65 : Enforced 60 22 21 := enforce pickProof13 bill65 (by decide +kernel)

theorem charge66 : Enforced 60 22 22 := enforce pickProof13 bill66 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
