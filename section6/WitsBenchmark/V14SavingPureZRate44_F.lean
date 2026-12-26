/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate43_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg44_0 : portion (spread 56 1301859361699071488 24 608 pick9) 0 = 1667784832992596658003006208139799959310764043825191157196028422 := (Fast.portion_eq 56 1301859361699071488 24 608 pick9 0).trans (by decide +kernel)
theorem seg44_1 : portion (spread 56 1301859361699071488 24 608 pick9) 500 = 51222927311810685052446127233582402465531451935852425630080452290 := (Fast.portion_eq 56 1301859361699071488 24 608 pick9 500).trans (by decide +kernel)
theorem seg44_2 : portion (spread 56 1301859361699071488 24 608 pick9) 1000 = 2469339876221976435811917604400432609763990342785975857467561 := (Fast.portion_eq 56 1301859361699071488 24 608 pick9 1000).trans (by decide +kernel)
theorem seg44_3 : portion (spread 56 1301859361699071488 24 608 pick9) 1500 = 63699204735234290535978369605170605194822985206363892 := (Fast.portion_eq 56 1301859361699071488 24 608 pick9 1500).trans (by decide +kernel)
theorem bill44 : Priced 56 1301859361699071488 121966139774808784 24 608 pick9 :=
  priced_join (by decide +kernel) seg44_0 seg44_1 seg44_2 seg44_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
