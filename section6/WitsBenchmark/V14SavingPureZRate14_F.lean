/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate13_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg14_0 : portion (spread 55 1312053570449548544 24 608 pick4) 0 = 1649417817095104159824483820176175966864300059461667234712100914 := (Fast.portion_eq 55 1312053570449548544 24 608 pick4 0).trans (by decide +kernel)
theorem seg14_1 : portion (spread 55 1312053570449548544 24 608 pick4) 500 = 48707113325157413390036090864507347834387018991517124760266313890 := (Fast.portion_eq 55 1312053570449548544 24 608 pick4 500).trans (by decide +kernel)
theorem seg14_2 : portion (spread 55 1312053570449548544 24 608 pick4) 1000 = 2846582700590391641706249015928404167870772476143822693779911 := (Fast.portion_eq 55 1312053570449548544 24 608 pick4 1000).trans (by decide +kernel)
theorem seg14_3 : portion (spread 55 1312053570449548544 24 608 pick4) 1500 = 93821927208499472725483105048431862221635890917320512 := (Fast.portion_eq 55 1312053570449548544 24 608 pick4 1500).trans (by decide +kernel)
theorem bill14 : Priced 55 1312053570449548544 116123586088314624 24 608 pick4 :=
  priced_join (by decide +kernel) seg14_0 seg14_1 seg14_2 seg14_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
