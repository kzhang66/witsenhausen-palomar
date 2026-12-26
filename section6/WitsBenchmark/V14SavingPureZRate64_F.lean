/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate63_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg64_0 : portion (spread 60 1566107937537272832 20 585 pick13) 0 = 2044200193352906051558729551206324964830313453332141526351299774 := (Fast.portion_eq 60 1566107937537272832 20 585 pick13 0).trans (by decide +kernel)
theorem seg64_1 : portion (spread 60 1566107937537272832 20 585 pick13) 500 = 35661562311619916193534661897865803228844551967237083908302205539 := (Fast.portion_eq 60 1566107937537272832 20 585 pick13 500).trans (by decide +kernel)
theorem seg64_2 : portion (spread 60 1566107937537272832 20 585 pick13) 1000 = 494023725989316450694053044694454143575175526842863013328722 := (Fast.portion_eq 60 1566107937537272832 20 585 pick13 1000).trans (by decide +kernel)
theorem seg64_3 : portion (spread 60 1566107937537272832 20 585 pick13) 1500 = 4775820466022283291809844540270094614885969115130579 := (Fast.portion_eq 60 1566107937537272832 20 585 pick13 1500).trans (by decide +kernel)
theorem bill64 : Priced 60 1566107937537272832 86947013863997424 20 585 pick13 :=
  priced_join (by decide +kernel) seg64_0 seg64_1 seg64_2 seg64_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
