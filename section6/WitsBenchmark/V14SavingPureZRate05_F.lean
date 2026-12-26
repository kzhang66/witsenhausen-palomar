/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate04_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg5_0 : portion (spread 54 1131159848388190208 27 617 pick1) 0 = 1429448429699598139349540132928278802842687533464197386960537945 := (Fast.portion_eq 54 1131159848388190208 27 617 pick1 0).trans (by decide +kernel)
theorem seg5_1 : portion (spread 54 1131159848388190208 27 617 pick1) 500 = 51787120712964058335949128030864277575821672984409524441423740667 := (Fast.portion_eq 54 1131159848388190208 27 617 pick1 500).trans (by decide +kernel)
theorem seg5_2 : portion (spread 54 1131159848388190208 27 617 pick1) 1000 = 4360620978653543983004758893907253302943405260996889274500406 := (Fast.portion_eq 54 1131159848388190208 27 617 pick1 1000).trans (by decide +kernel)
theorem seg5_3 : portion (spread 54 1131159848388190208 27 617 pick1) 1500 = 183609561911234881407015426423344611692580489863720981 := (Fast.portion_eq 54 1131159848388190208 27 617 pick1 1500).trans (by decide +kernel)
theorem bill5 : Priced 54 1131159848388190208 122722221729181168 27 617 pick1 :=
  priced_join (by decide +kernel) seg5_0 seg5_1 seg5_2 seg5_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
