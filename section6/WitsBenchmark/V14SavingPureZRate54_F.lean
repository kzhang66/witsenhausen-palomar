/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate53_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick11 (i : Nat) : Nat × Nat := if 635 ≤ i then (635, 14331739227911286784) else if 630 ≤ i then (630, 16651105392848910336) else if 625 ≤ i then (625, 19345824424687734784) else if 620 ≤ i then (620, 22476641270411059200) else if 615 ≤ i then (615, 26114131489484718080) else if 610 ≤ i then (610, 30340292183584948224) else if 605 ≤ i then (605, 35250390393271361536) else if 600 ≤ i then (600, 40955110628455178240) else if 595 ≤ i then (595, 47583049942856073216) else (590, 55283616797068148736)

theorem seg54_0 : portion (spread 58 1586600252171068416 20 592 pick11) 0 = 1989889549130144236217336863439561551402158283495924096362503894 := (Fast.portion_eq 58 1586600252171068416 20 592 pick11 0).trans (by decide +kernel)
theorem seg54_1 : portion (spread 58 1586600252171068416 20 592 pick11) 500 = 42336560606221932155973546284645058410034902696167999764263241265 := (Fast.portion_eq 58 1586600252171068416 20 592 pick11 500).trans (by decide +kernel)
theorem seg54_2 : portion (spread 58 1586600252171068416 20 592 pick11) 1000 = 1009049439396963268664952064541239192556156198853152600821031 := (Fast.portion_eq 58 1586600252171068416 20 592 pick11 1000).trans (by decide +kernel)
theorem seg54_3 : portion (spread 58 1586600252171068416 20 592 pick11) 1500 = 15938405640231153550552544225601568217092750734104926 := (Fast.portion_eq 58 1586600252171068416 20 592 pick11 1500).trans (by decide +kernel)
theorem bill54 : Priced 58 1586600252171068416 102214467767643216 20 592 pick11 :=
  priced_join (by decide +kernel) seg54_0 seg54_1 seg54_2 seg54_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
