/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate12_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg13_0 : portion (spread 55 1382603783206339840 23 606 pick4) 0 = 1717869262511382170219667479740049911385022465273134037622527253 := (Fast.portion_eq 55 1382603783206339840 23 606 pick4 0).trans (by decide +kernel)
theorem seg13_1 : portion (spread 55 1382603783206339840 23 606 pick4) 500 = 48513199911226939338082156302996779364459986209335698722540190516 := (Fast.portion_eq 55 1382603783206339840 23 606 pick4 500).trans (by decide +kernel)
theorem seg13_2 : portion (spread 55 1382603783206339840 23 606 pick4) 1000 = 2722094707148400732862542120310095440752988325207356304081237 := (Fast.portion_eq 55 1382603783206339840 23 606 pick4 1000).trans (by decide +kernel)
theorem seg13_3 : portion (spread 55 1382603783206339840 23 606 pick4) 1500 = 89718902913334324818229007487190873945581533704654045 := (Fast.portion_eq 55 1382603783206339840 23 606 pick4 1500).trans (by decide +kernel)
theorem bill13 : Priced 55 1382603783206339840 115833888143373664 23 606 pick4 :=
  priced_join (by decide +kernel) seg13_0 seg13_1 seg13_2 seg13_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
