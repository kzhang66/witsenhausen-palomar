/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingCertified
public import WitsBenchmark.V14SavingPureCheckT040_F
public import WitsBenchmark.V14SavingPureZRate24_F

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxRecDepth 64000
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem pickProof5 : GoodPick 55 23 605 pick5 :=
  new_pick (new_pick (new_pick (new_pick (new_pick (new_pick (new_pick (first_pick (picked ⟨329,by decide⟩ ⟨61,by decide⟩ (by decide) (by decide +kernel) rfl go32)) (picked ⟨323,by decide⟩ ⟨62,by decide⟩ (by decide) (by decide +kernel) rfl go33)) (picked ⟨317,by decide⟩ ⟨63,by decide⟩ (by decide) (by decide +kernel) rfl go34)) (picked ⟨300,by decide⟩ ⟨66,by decide⟩ (by decide) (by decide +kernel) rfl go35)) (picked ⟨289,by decide⟩ ⟨68,by decide⟩ (by decide) (by decide +kernel) rfl go36)) (picked ⟨278,by decide⟩ ⟨70,by decide⟩ (by decide) (by decide +kernel) rfl go37)) (picked ⟨234,by decide⟩ ⟨78,by decide⟩ (by decide) (by decide +kernel) rfl go38)) (picked ⟨135,by decide⟩ ⟨96,by decide⟩ (by decide) (by decide +kernel) rfl go39)

theorem charge19 : Enforced 55 23 23 := enforce pickProof5 bill19 (by decide +kernel)

theorem charge20 : Enforced 55 23 24 := enforce pickProof5 bill20 (by decide +kernel)

theorem charge21 : Enforced 55 23 25 := enforce pickProof5 bill21 (by decide +kernel)

theorem charge22 : Enforced 55 23 26 := enforce pickProof5 bill22 (by decide +kernel)

theorem charge23 : Enforced 55 23 27 := enforce pickProof5 bill23 (by decide +kernel)

theorem charge24 : Enforced 55 23 28 := enforce pickProof5 bill24 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
