/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate56_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg57_0 : portion (spread 58 1351943951572035584 23 599 pick11) 0 = 1779002561863486464961751100144660392557658022247881638995706470 := (Fast.portion_eq 58 1351943951572035584 23 599 pick11 0).trans (by decide +kernel)
theorem seg57_1 : portion (spread 58 1351943951572035584 23 599 pick11) 500 = 43163850904987903960758245626942481865341559824751795653032845560 := (Fast.portion_eq 58 1351943951572035584 23 599 pick11 500).trans (by decide +kernel)
theorem seg57_2 : portion (spread 58 1351943951572035584 23 599 pick11) 1000 = 1167600104660289682358403535759068829111415502875044654441940 := (Fast.portion_eq 58 1351943951572035584 23 599 pick11 1000).trans (by decide +kernel)
theorem seg57_3 : portion (spread 58 1351943951572035584 23 599 pick11) 1500 = 18442777022342395810823898827157821135480391728938277 := (Fast.portion_eq 58 1351943951572035584 23 599 pick11 1500).trans (by decide +kernel)
theorem bill57 : Priced 58 1351943951572035584 103636508503708896 23 599 pick11 :=
  priced_join (by decide +kernel) seg57_0 seg57_1 seg57_2 seg57_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
