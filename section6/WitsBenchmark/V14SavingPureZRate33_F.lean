/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate32_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg33_0 : portion (spread 56 1111481178464736640 27 612 pick7) 0 = 1458309255456444578313588792996022595497303217464234687590979435 := (Fast.portion_eq 56 1111481178464736640 27 612 pick7 0).trans (by decide +kernel)
theorem seg33_1 : portion (spread 56 1111481178464736640 27 612 pick7) 500 = 45749205027139743860600025266498118915354015117127652471536568903 := (Fast.portion_eq 56 1111481178464736640 27 612 pick7 500).trans (by decide +kernel)
theorem seg33_2 : portion (spread 56 1111481178464736640 27 612 pick7) 1000 = 2346837146229194429396149437563507780450657318669622549471452 := (Fast.portion_eq 56 1111481178464736640 27 612 pick7 1000).trans (by decide +kernel)
theorem seg33_3 : portion (spread 56 1111481178464736640 27 612 pick7) 1500 = 60539190494384683277915622230851171318039668382220866 := (Fast.portion_eq 56 1111481178464736640 27 612 pick7 1500).trans (by decide +kernel)
theorem bill33 : Priced 56 1111481178464736640 108861641118563520 27 612 pick7 :=
  priced_join (by decide +kernel) seg33_0 seg33_1 seg33_2 seg33_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
