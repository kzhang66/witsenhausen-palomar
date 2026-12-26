/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate21_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg22_0 : portion (spread 55 1181569359841648128 26 614 pick5) 0 = 1511878772583327403154805041024316142553223250227220309743759718 := (Fast.portion_eq 55 1181569359841648128 26 614 pick5 0).trans (by decide +kernel)
theorem seg22_1 : portion (spread 55 1181569359841648128 26 614 pick5) 500 = 51670005337464116033248476135044840686379916294362513485661710040 := (Fast.portion_eq 55 1181569359841648128 26 614 pick5 500).trans (by decide +kernel)
theorem seg22_2 : portion (spread 55 1181569359841648128 26 614 pick5) 1000 = 3380303081949976394632668638063600101566409278289702951132247 := (Fast.portion_eq 55 1181569359841648128 26 614 pick5 1000).trans (by decide +kernel)
theorem seg22_3 : portion (spread 55 1181569359841648128 26 614 pick5) 1500 = 111412818012064950296521907663160225111614277251075860 := (Fast.portion_eq 55 1181569359841648128 26 614 pick5 1500).trans (by decide +kernel)
theorem bill22 : Priced 55 1181569359841648128 122639867737465424 26 614 pick5 :=
  priced_join (by decide +kernel) seg22_0 seg22_1 seg22_2 seg22_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
