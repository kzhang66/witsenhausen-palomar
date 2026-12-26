/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate59_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg60_0 : portion (spread 58 1426028803824740352 22 598 pick12) 0 = 1850944007865929305349012572831501482630593735049237647633576583 := (Fast.portion_eq 58 1426028803824740352 22 598 pick12 0).trans (by decide +kernel)
theorem seg60_1 : portion (spread 58 1426028803824740352 22 598 pick12) 500 = 45252514014645711053965823060983156914234422091621175348706174102 := (Fast.portion_eq 58 1426028803824740352 22 598 pick12 500).trans (by decide +kernel)
theorem seg60_2 : portion (spread 58 1426028803824740352 22 598 pick12) 1000 = 1213420946895291865687638662306012608526429809545080706141837 := (Fast.portion_eq 58 1426028803824740352 22 598 pick12 1000).trans (by decide +kernel)
theorem seg60_3 : portion (spread 58 1426028803824740352 22 598 pick12) 1500 = 19166530269431501930855042829867672839661648574232949 := (Fast.portion_eq 58 1426028803824740352 22 598 pick12 1500).trans (by decide +kernel)
theorem bill60 : Priced 58 1426028803824740352 108618513777740496 22 598 pick12 :=
  priced_join (by decide +kernel) seg60_0 seg60_1 seg60_2 seg60_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
