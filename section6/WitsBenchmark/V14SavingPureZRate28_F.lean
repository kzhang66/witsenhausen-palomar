/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate27_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg28_0 : portion (spread 56 1446567517526958336 22 600 pick7) 0 = 1806543641615404528391645060162055011346819177684030229691502554 := (Fast.portion_eq 56 1446567517526958336 22 600 pick7 0).trans (by decide +kernel)
theorem seg28_1 : portion (spread 56 1446567517526958336 22 600 pick7) 500 = 45333773820181118298745240170418638464889865649281693213054399545 := (Fast.portion_eq 56 1446567517526958336 22 600 pick7 500).trans (by decide +kernel)
theorem seg28_2 : portion (spread 56 1446567517526958336 22 600 pick7) 1000 = 1892105769209962787443243176464708861334782631653006535145132 := (Fast.portion_eq 56 1446567517526958336 22 600 pick7 1000).trans (by decide +kernel)
theorem seg28_3 : portion (spread 56 1446567517526958336 22 600 pick7) 1500 = 48808984772795637206865598504355315515971223769139188 := (Fast.portion_eq 56 1446567517526958336 22 600 pick7 1500).trans (by decide +kernel)
theorem bill28 : Priced 56 1446567517526958336 108705070799084784 22 600 pick7 :=
  priced_join (by decide +kernel) seg28_0 seg28_1 seg28_2 seg28_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
