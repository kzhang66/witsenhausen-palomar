/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate58_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick12 (i : Nat) : Nat × Nat := if 825 ≤ i then (825, 63132259512745208) else if 775 ≤ i then (775, 269140051904191616) else if 700 ≤ i then (700, 2369020560656247808) else if 675 ≤ i then (675, 4891390428047022080) else if 650 ≤ i then (650, 10099405938868031488) else if 620 ≤ i then (620, 24227215390493036544) else if 615 ≤ i then (615, 28148008446635126784) else if 610 ≤ i then (610, 32703320077895979008) else if 605 ≤ i then (605, 37995837117410041856) else if 600 ≤ i then (600, 44144864644128595968) else (595, 51289015384148770816)

theorem seg59_0 : portion (spread 58 1504173414122322688 21 595 pick12) 0 = 1921490423105635335302212524235393755676559452626074523880728484 := (Fast.portion_eq 58 1504173414122322688 21 595 pick12 0).trans (by decide +kernel)
theorem seg59_1 : portion (spread 58 1504173414122322688 21 595 pick12) 500 = 44968798320352107024889445608577548774333154319704792864612047851 := (Fast.portion_eq 58 1504173414122322688 21 595 pick12 500).trans (by decide +kernel)
theorem seg59_2 : portion (spread 58 1504173414122322688 21 595 pick12) 1000 = 1155881955507659279357815445024056277696878103170980514891988 := (Fast.portion_eq 58 1504173414122322688 21 595 pick12 1000).trans (by decide +kernel)
theorem seg59_3 : portion (spread 58 1504173414122322688 21 595 pick12) 1500 = 18257679647787308400778977903401933191683053825431508 := (Fast.portion_eq 58 1504173414122322688 21 595 pick12 1500).trans (by decide +kernel)
theorem bill59 : Priced 58 1504173414122322688 108126730917801776 21 595 pick12 :=
  priced_join (by decide +kernel) seg59_0 seg59_1 seg59_2 seg59_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
