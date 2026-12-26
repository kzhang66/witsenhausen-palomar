/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate00_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg1_0 : portion (spread 53 1141129453729086336 27 621 pick0) 0 = 1415648771260032696232245422270007076026554189931590776631254278 := (Fast.portion_eq 53 1141129453729086336 27 621 pick0 0).trans (by decide +kernel)
theorem seg1_1 : portion (spread 53 1141129453729086336 27 621 pick0) 500 = 55263668280030731353330945031701244206300288870705081690165427708 := (Fast.portion_eq 53 1141129453729086336 27 621 pick0 500).trans (by decide +kernel)
theorem seg1_2 : portion (spread 53 1141129453729086336 27 621 pick0) 1000 = 5943904970421985501510010704902529908375313462076467567358867 := (Fast.portion_eq 53 1141129453729086336 27 621 pick0 1000).trans (by decide +kernel)
theorem seg1_3 : portion (spread 53 1141129453729086336 27 621 pick0) 1500 = 319686115838854816772565505709323669613520132626664834 := (Fast.portion_eq 53 1141129453729086336 27 621 pick0 1500).trans (by decide +kernel)
theorem bill1 : Priced 53 1141129453729086336 130710425592673328 27 621 pick0 :=
  priced_join (by decide +kernel) seg1_0 seg1_1 seg1_2 seg1_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
