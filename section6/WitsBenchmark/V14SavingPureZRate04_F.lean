/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate03_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg4_0 : portion (spread 54 1191595923503870464 26 615 pick1) 0 = 1496526666306299428904001259983661572534281442716289506861791009 := (Fast.portion_eq 54 1191595923503870464 26 615 pick1 0).trans (by decide +kernel)
theorem seg4_1 : portion (spread 54 1191595923503870464 26 615 pick1) 500 = 51810866956637324319046374545112786752301971678484570394210120702 := (Fast.portion_eq 54 1191595923503870464 26 615 pick1 500).trans (by decide +kernel)
theorem seg4_2 : portion (spread 54 1191595923503870464 26 615 pick1) 1000 = 4189965565844568178452653150669482797185052165529574101543473 := (Fast.portion_eq 54 1191595923503870464 26 615 pick1 1000).trans (by decide +kernel)
theorem seg4_3 : portion (spread 54 1191595923503870464 26 615 pick1) 1500 = 176424002520546982192813377389398069511031237052846244 := (Fast.portion_eq 54 1191595923503870464 26 615 pick1 1500).trans (by decide +kernel)
theorem bill4 : Priced 54 1191595923503870464 122931139925338128 26 615 pick1 :=
  priced_join (by decide +kernel) seg4_0 seg4_1 seg4_2 seg4_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
