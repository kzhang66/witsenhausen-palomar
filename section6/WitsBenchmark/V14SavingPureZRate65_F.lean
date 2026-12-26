/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate64_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg65_0 : portion (spread 60 1483780942270015744 21 587 pick13) 0 = 1972336515363606252919797878275295204449786049624415674577965492 := (Fast.portion_eq 60 1483780942270015744 21 587 pick13 0).trans (by decide +kernel)
theorem seg65_1 : portion (spread 60 1483780942270015744 21 587 pick13) 500 = 35965556767700707083938266569218715823204336130601853123909423065 := (Fast.portion_eq 60 1483780942270015744 21 587 pick13 500).trans (by decide +kernel)
theorem seg65_2 : portion (spread 60 1483780942270015744 21 587 pick13) 1000 = 519762410594807978999024629278317081044803314804196500929407 := (Fast.portion_eq 60 1483780942270015744 21 587 pick13 1000).trans (by decide +kernel)
theorem seg65_3 : portion (spread 60 1483780942270015744 21 587 pick13) 1500 = 5024640712302171708786287387412645672598144856489088 := (Fast.portion_eq 60 1483780942270015744 21 587 pick13 1500).trans (by decide +kernel)
theorem bill65 : Priced 60 1483780942270015744 87482445637382624 21 587 pick13 :=
  priced_join (by decide +kernel) seg65_0 seg65_1 seg65_2 seg65_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
