/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate39_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg40_0 : portion (spread 56 1171627163687833600 26 611 pick8) 0 = 1527703997116068563001188149951218220699940794396154987229744220 := (Fast.portion_eq 56 1171627163687833600 26 611 pick8 0).trans (by decide +kernel)
theorem seg40_1 : portion (spread 56 1171627163687833600 26 611 pick8) 500 = 48476546088707332386802854374453595984762266124688050238208771377 := (Fast.portion_eq 56 1171627163687833600 26 611 pick8 500).trans (by decide +kernel)
theorem seg40_2 : portion (spread 56 1171627163687833600 26 611 pick8) 1000 = 2467539526576393811425812944693205865689969785014243752316211 := (Fast.portion_eq 56 1171627163687833600 26 611 pick8 1000).trans (by decide +kernel)
theorem seg40_3 : portion (spread 56 1171627163687833600 26 611 pick8) 1500 = 63652787724000315742466475650587630396882093188192467 := (Fast.portion_eq 56 1171627163687833600 26 611 pick8 1500).trans (by decide +kernel)
theorem bill40 : Priced 56 1171627163687833600 115310637847698688 26 611 pick8 :=
  priced_join (by decide +kernel) seg40_0 seg40_1 seg40_2 seg40_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
