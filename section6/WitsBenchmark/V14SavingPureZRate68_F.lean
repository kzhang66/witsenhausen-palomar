/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate67_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg68_0 : portion (spread 60 1483780942270015744 21 589 pick14) 0 = 1972336515363606252919797878275295204449786049624415674577965492 := (Fast.portion_eq 60 1483780942270015744 21 589 pick14 0).trans (by decide +kernel)
theorem seg68_1 : portion (spread 60 1483780942270015744 21 589 pick14) 500 = 38242167759240962139097270728123680641601285947341350934299422751 := (Fast.portion_eq 60 1483780942270015744 21 589 pick14 500).trans (by decide +kernel)
theorem seg68_2 : portion (spread 60 1483780942270015744 21 589 pick14) 1000 = 574426507024234065911144756843646317901033557443873411094408 := (Fast.portion_eq 60 1483780942270015744 21 589 pick14 1000).trans (by decide +kernel)
theorem seg68_3 : portion (spread 60 1483780942270015744 21 589 pick14) 1500 = 5553086788767493628141480397029551964110273874610808 := (Fast.portion_eq 60 1483780942270015744 21 589 pick14 1500).trans (by decide +kernel)
theorem bill68 : Priced 60 1483780942270015744 92732079223808912 21 589 pick14 :=
  priced_join (by decide +kernel) seg68_0 seg68_1 seg68_2 seg68_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
