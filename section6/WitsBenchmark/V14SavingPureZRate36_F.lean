/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate35_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg36_0 : portion (spread 56 1446567517526958336 22 602 pick8) 0 = 1806543641615404528391645060162055011346819177684030229691502554 := (Fast.portion_eq 56 1446567517526958336 22 602 pick8 0).trans (by decide +kernel)
theorem seg36_1 : portion (spread 56 1446567517526958336 22 602 pick8) 500 = 48038836994911091698949748651846716531448685050241735416733677594 := (Fast.portion_eq 56 1446567517526958336 22 602 pick8 500).trans (by decide +kernel)
theorem seg36_2 : portion (spread 56 1446567517526958336 22 602 pick8) 1000 = 2070295602019246752403273042312243111636093788115085968704025 := (Fast.portion_eq 56 1446567517526958336 22 602 pick8 1000).trans (by decide +kernel)
theorem seg36_3 : portion (spread 56 1446567517526958336 22 602 pick8) 1500 = 53405535951429801311767009257138401377393705596206862 := (Fast.portion_eq 56 1446567517526958336 22 602 pick8 1500).trans (by decide +kernel)
theorem bill36 : Priced 56 1446567517526958336 114942932687874832 22 602 pick8 :=
  priced_join (by decide +kernel) seg36_0 seg36_1 seg36_2 seg36_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
