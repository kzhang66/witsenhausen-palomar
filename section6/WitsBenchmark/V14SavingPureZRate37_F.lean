/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate36_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg37_0 : portion (spread 56 1372307350786301184 23 604 pick8) 0 = 1737594901782518256853293284187946888202682087286097304914198764 := (Fast.portion_eq 56 1372307350786301184 23 604 pick8 0).trans (by decide +kernel)
theorem seg37_1 : portion (spread 56 1372307350786301184 23 604 pick8) 500 = 48285203103083200177867878316683102692221074059610113711156052543 := (Fast.portion_eq 56 1372307350786301184 23 604 pick8 500).trans (by decide +kernel)
theorem seg37_2 : portion (spread 56 1372307350786301184 23 604 pick8) 1000 = 2169005767726077145594687110075261765463289185143073026508525 := (Fast.portion_eq 56 1372307350786301184 23 604 pick8 1000).trans (by decide +kernel)
theorem seg37_3 : portion (spread 56 1372307350786301184 23 604 pick8) 1500 = 55951854058219173195755171675782434636032087423249833 := (Fast.portion_eq 56 1372307350786301184 23 604 pick8 1500).trans (by decide +kernel)
theorem bill37 : Priced 56 1372307350786301184 115352372188666128 23 604 pick8 :=
  priced_join (by decide +kernel) seg37_0 seg37_1 seg37_2 seg37_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
