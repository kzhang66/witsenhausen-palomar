/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate19_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg20_0 : portion (spread 55 1312053570449548544 24 610 pick5) 0 = 1649417817095104159824483820176175966864300059461667234712100914 := (Fast.portion_eq 55 1312053570449548544 24 610 pick5 0).trans (by decide +kernel)
theorem seg20_1 : portion (spread 55 1312053570449548544 24 610 pick5) 500 = 51574203695948954932566441718016082843384450161554046707402149389 := (Fast.portion_eq 55 1312053570449548544 24 610 pick5 500).trans (by decide +kernel)
theorem seg20_2 : portion (spread 55 1312053570449548544 24 610 pick5) 1000 = 3106885035501316359956801005772712712227391895363939529743225 := (Fast.portion_eq 55 1312053570449548544 24 610 pick5 1000).trans (by decide +kernel)
theorem seg20_3 : portion (spread 55 1312053570449548544 24 610 pick5) 1500 = 102401216687116209894581350368721414613186147171598095 := (Fast.portion_eq 55 1312053570449548544 24 610 pick5 1500).trans (by decide +kernel)
theorem bill20 : Priced 55 1312053570449548544 122735246592989360 24 610 pick5 :=
  priced_join (by decide +kernel) seg20_0 seg20_1 seg20_2 seg20_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
