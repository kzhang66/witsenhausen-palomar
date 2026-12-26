/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate40_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg41_0 : portion (spread 56 1111481178464736640 27 613 pick8) 0 = 1458309255456444578313588792996022595497303217464234687590979435 := (Fast.portion_eq 56 1111481178464736640 27 613 pick8 0).trans (by decide +kernel)
theorem seg41_1 : portion (spread 56 1111481178464736640 27 613 pick8) 500 = 48383365082108028270563382984389958747660059725304787672962218100 := (Fast.portion_eq 56 1111481178464736640 27 613 pick8 500).trans (by decide +kernel)
theorem seg41_2 : portion (spread 56 1111481178464736640 27 613 pick8) 1000 = 2567851886650838623404679213071824348691765727930568705974323 := (Fast.portion_eq 56 1111481178464736640 27 613 pick8 1000).trans (by decide +kernel)
theorem seg41_3 : portion (spread 56 1111481178464736640 27 613 pick8) 1500 = 66240425394398953169972597652795999174383613214016333 := (Fast.portion_eq 56 1111481178464736640 27 613 pick8 1500).trans (by decide +kernel)
theorem bill41 : Priced 56 1111481178464736640 114936110291823536 27 613 pick8 :=
  priced_join (by decide +kernel) seg41_0 seg41_1 seg41_2 seg41_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
