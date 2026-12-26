/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate37_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg38_0 : portion (spread 56 1301859361699071488 24 607 pick8) 0 = 1667784832992596658003006208139799959310764043825191157196028422 := (Fast.portion_eq 56 1301859361699071488 24 607 pick8 0).trans (by decide +kernel)
theorem seg38_1 : portion (spread 56 1301859361699071488 24 607 pick8) 500 = 48438799526892422025077408376868451740731308758453266989415051171 := (Fast.portion_eq 56 1301859361699071488 24 607 pick8 500).trans (by decide +kernel)
theorem seg38_2 : portion (spread 56 1301859361699071488 24 607 pick8) 1000 = 2268116473231609089577340630686765056020560500438829832698793 := (Fast.portion_eq 56 1301859361699071488 24 607 pick8 1000).trans (by decide +kernel)
theorem seg38_3 : portion (spread 56 1301859361699071488 24 607 pick8) 1500 = 58508502055910603597193032785024517390168219475143068 := (Fast.portion_eq 56 1301859361699071488 24 607 pick8 1500).trans (by decide +kernel)
theorem bill38 : Priced 56 1301859361699071488 115545914195561632 24 607 pick8 :=
  priced_join (by decide +kernel) seg38_0 seg38_1 seg38_2 seg38_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
