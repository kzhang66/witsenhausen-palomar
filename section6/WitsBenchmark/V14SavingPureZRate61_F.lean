/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate60_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg61_0 : portion (spread 58 1351943951572035584 23 600 pick12) 0 = 1779002561863486464961751100144660392557658022247881638995706470 := (Fast.portion_eq 58 1351943951572035584 23 600 pick12 0).trans (by decide +kernel)
theorem seg61_1 : portion (spread 58 1351943951572035584 23 600 pick12) 500 = 45435365595062195658143724765578603262507436998225356317631599226 := (Fast.portion_eq 58 1351943951572035584 23 600 pick12 500).trans (by decide +kernel)
theorem seg61_2 : portion (spread 58 1351943951572035584 23 600 pick12) 1000 = 1271186949294705909610031275115434790588661364129952202528914 := (Fast.portion_eq 58 1351943951572035584 23 600 pick12 1000).trans (by decide +kernel)
theorem seg61_3 : portion (spread 58 1351943951572035584 23 600 pick12) 1500 = 20078966100628829942043410657363843199134017077495322 := (Fast.portion_eq 58 1351943951572035584 23 600 pick12 1500).trans (by decide +kernel)
theorem bill61 : Priced 58 1351943951572035584 108874503627299728 23 600 pick12 :=
  priced_join (by decide +kernel) seg61_0 seg61_1 seg61_2 seg61_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
