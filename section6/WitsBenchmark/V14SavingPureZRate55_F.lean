/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate54_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg55_0 : portion (spread 58 1504173414122322688 21 594 pick11) 0 = 1921490423105635335302212524235393755676559452626074523880728484 := (Fast.portion_eq 58 1504173414122322688 21 594 pick11 0).trans (by decide +kernel)
theorem seg55_1 : portion (spread 58 1504173414122322688 21 594 pick11) 500 = 42712817905091648111519530016845959599122239832452675099994065980 := (Fast.portion_eq 58 1504173414122322688 21 594 pick11 500).trans (by decide +kernel)
theorem seg55_2 : portion (spread 58 1504173414122322688 21 594 pick11) 1000 = 1061691152470572122030041025805121196467159404896105748253217 := (Fast.portion_eq 58 1504173414122322688 21 594 pick11 1000).trans (by decide +kernel)
theorem seg55_3 : portion (spread 58 1504173414122322688 21 594 pick11) 1500 = 16769903041918079236117491674177456045522522022168767 := (Fast.portion_eq 58 1504173414122322688 21 594 pick11 1500).trans (by decide +kernel)
theorem bill55 : Priced 58 1504173414122322688 102924577058995584 21 594 pick11 :=
  priced_join (by decide +kernel) seg55_0 seg55_1 seg55_2 seg55_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
