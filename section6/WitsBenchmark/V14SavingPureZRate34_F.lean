/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate33_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg34_0 : portion (spread 56 1054422813305982592 28 614 pick7) 0 = 1389821516744633174521379118538523638051248650612889538023466264 := (Fast.portion_eq 56 1054422813305982592 28 614 pick7 0).trans (by decide +kernel)
theorem seg34_1 : portion (spread 56 1054422813305982592 28 614 pick7) 500 = 45598846536573510607778224246702816562486925372290390024285210728 := (Fast.portion_eq 56 1054422813305982592 28 614 pick7 500).trans (by decide +kernel)
theorem seg34_2 : portion (spread 56 1054422813305982592 28 614 pick7) 1000 = 2438881635481083479166417120298326396435870369979761402199447 := (Fast.portion_eq 56 1054422813305982592 28 614 pick7 1000).trans (by decide +kernel)
theorem seg34_3 : portion (spread 56 1054422813305982592 28 614 pick7) 1500 = 62913554067011012048014248703738257648288959888498581 := (Fast.portion_eq 56 1054422813305982592 28 614 pick7 1500).trans (by decide +kernel)
theorem bill34 : Priced 56 1054422813305982592 108357343602977120 28 614 pick7 :=
  priced_join (by decide +kernel) seg34_0 seg34_1 seg34_2 seg34_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
