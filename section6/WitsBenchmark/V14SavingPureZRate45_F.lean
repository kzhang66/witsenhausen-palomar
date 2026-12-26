/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate44_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg45_0 : portion (spread 56 1235027850482434816 25 610 pick9) 0 = 1597663677393295456212864152535657718145352745671692677548385928 := (Fast.portion_eq 56 1235027850482434816 25 610 pick9 0).trans (by decide +kernel)
theorem seg45_1 : portion (spread 56 1235027850482434816 25 610 pick9) 500 = 51261002063348399677640724331677058455204557414355759129121161966 := (Fast.portion_eq 56 1235027850482434816 25 610 pick9 500).trans (by decide +kernel)
theorem seg45_2 : portion (spread 56 1235027850482434816 25 610 pick9) 1000 = 2577679676222498743831526491152739034746473732795665928113351 := (Fast.portion_eq 56 1235027850482434816 25 610 pick9 1000).trans (by decide +kernel)
theorem seg45_3 : portion (spread 56 1235027850482434816 25 610 pick9) 1500 = 66493917372385607928173119842180592791452697108048112 := (Fast.portion_eq 56 1235027850482434816 25 610 pick9 1500).trans (by decide +kernel)
theorem bill45 : Priced 56 1235027850482434816 121892610904767280 25 610 pick9 :=
  priced_join (by decide +kernel) seg45_0 seg45_1 seg45_2 seg45_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
