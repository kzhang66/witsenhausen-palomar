/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate07_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg8_0 : portion (spread 54 1131159848388190208 27 619 pick2) 0 = 1429448429699598139349540132928278802842687533464197386960537945 := (Fast.portion_eq 54 1131159848388190208 27 619 pick2 0).trans (by decide +kernel)
theorem seg8_1 : portion (spread 54 1131159848388190208 27 619 pick2) 500 = 54808873950959451912630903614255976201463534161127888204548736499 := (Fast.portion_eq 54 1131159848388190208 27 619 pick2 500).trans (by decide +kernel)
theorem seg8_2 : portion (spread 54 1131159848388190208 27 619 pick2) 1000 = 4771289189772859184894196631780629704212781960606629515207207 := (Fast.portion_eq 54 1131159848388190208 27 619 pick2 1000).trans (by decide +kernel)
theorem seg8_3 : portion (spread 54 1131159848388190208 27 619 pick2) 1500 = 200900860886417894394173627882965402243409032699421885 := (Fast.portion_eq 54 1131159848388190208 27 619 pick2 1500).trans (by decide +kernel)
theorem bill8 : Priced 54 1131159848388190208 129690857245159888 27 619 pick2 :=
  priced_join (by decide +kernel) seg8_0 seg8_1 seg8_2 seg8_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
