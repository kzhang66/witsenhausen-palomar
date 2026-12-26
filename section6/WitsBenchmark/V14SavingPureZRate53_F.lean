/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate52_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg53_0 : portion (spread 58 1151993040270976640 26 604 pick10) 0 = 1560863848945435088386878347490404567019131207588289144497958715 := (Fast.portion_eq 58 1151993040270976640 26 604 pick10 0).trans (by decide +kernel)
theorem seg53_1 : portion (spread 58 1151993040270976640 26 604 pick10) 500 = 40744015689347946516940772757354503942641841536422887941717147793 := (Fast.portion_eq 58 1151993040270976640 26 604 pick10 500).trans (by decide +kernel)
theorem seg53_2 : portion (spread 58 1151993040270976640 26 604 pick10) 1000 = 1213724836313880750211426046678072722624567722496680655649609 := (Fast.portion_eq 58 1151993040270976640 26 604 pick10 1000).trans (by decide +kernel)
theorem seg53_3 : portion (spread 58 1151993040270976640 26 604 pick10) 1500 = 19171338832692371767371266445772464365239495265506148 := (Fast.portion_eq 58 1151993040270976640 26 604 pick10 1500).trans (by decide +kernel)
theorem bill53 : Priced 58 1151993040270976640 97554206994877360 26 604 pick10 :=
  priced_join (by decide +kernel) seg53_0 seg53_1 seg53_2 seg53_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
