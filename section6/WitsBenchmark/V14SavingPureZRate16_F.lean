/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate15_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg16_0 : portion (spread 55 1181569359841648128 26 612 pick4) 0 = 1511878772583327403154805041024316142553223250227220309743759718 := (Fast.portion_eq 55 1181569359841648128 26 612 pick4 0).trans (by decide +kernel)
theorem seg16_1 : portion (spread 55 1181569359841648128 26 612 pick4) 500 = 48841830243402942010863106180108685738390490326907046534580886745 := (Fast.portion_eq 55 1181569359841648128 26 612 pick4 500).trans (by decide +kernel)
theorem seg16_2 : portion (spread 55 1181569359841648128 26 612 pick4) 1000 = 3097092874135831820177532979484246846632136244840677279268507 := (Fast.portion_eq 55 1181569359841648128 26 612 pick4 1000).trans (by decide +kernel)
theorem seg16_3 : portion (spread 55 1181569359841648128 26 612 pick4) 1500 = 102078526406181157631029066268545995380110238572277847 := (Fast.portion_eq 55 1181569359841648128 26 612 pick4 1500).trans (by decide +kernel)
theorem bill16 : Priced 55 1181569359841648128 116117886929630944 26 612 pick4 :=
  priced_join (by decide +kernel) seg16_0 seg16_1 seg16_2 seg16_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
