/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate49_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg50_0 : portion (spread 58 1351943951572035584 23 597 pick10) 0 = 1779002561863486464961751100144660392557658022247881638995706470 := (Fast.portion_eq 58 1351943951572035584 23 597 pick10 0).trans (by decide +kernel)
theorem seg50_1 : portion (spread 58 1351943951572035584 23 597 pick10) 500 = 40667933576130622968035578881572216408152928822728722810122534399 := (Fast.portion_eq 58 1351943951572035584 23 597 pick10 500).trans (by decide +kernel)
theorem seg50_2 : portion (spread 58 1351943951572035584 23 597 pick10) 1000 = 1067105505607264459648735262685408903022985792812433464950771 := (Fast.portion_eq 58 1351943951572035584 23 597 pick10 1000).trans (by decide +kernel)
theorem seg50_3 : portion (spread 58 1351943951572035584 23 597 pick10) 1500 = 16855429063181026387403633602524348134791686932081129 := (Fast.portion_eq 58 1351943951572035584 23 597 pick10 1500).trans (by decide +kernel)
theorem bill50 : Priced 58 1351943951572035584 97881083254591632 23 597 pick10 :=
  priced_join (by decide +kernel) seg50_0 seg50_1 seg50_2 seg50_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
