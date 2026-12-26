/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate50_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg51_0 : portion (spread 58 1281707945372579328 24 599 pick10) 0 = 1706316086824281718703828238807739563115688388554977028450138794 := (Fast.portion_eq 58 1281707945372579328 24 599 pick10 0).trans (by decide +kernel)
theorem seg51_1 : portion (spread 58 1281707945372579328 24 599 pick10) 500 = 40770266486325810275781062695630907511691663903889492402508495815 := (Fast.portion_eq 58 1281707945372579328 24 599 pick10 500).trans (by decide +kernel)
theorem seg51_2 : portion (spread 58 1281707945372579328 24 599 pick10) 1000 = 1115788051169788357587162892337137049682851463992138199551531 := (Fast.portion_eq 58 1281707945372579328 24 599 pick10 1000).trans (by decide +kernel)
theorem seg51_3 : portion (spread 58 1281707945372579328 24 599 pick10) 1500 = 17624389357021131162880279943524762176257351679832028 := (Fast.portion_eq 58 1281707945372579328 24 599 pick10 1500).trans (by decide +kernel)
theorem bill51 : Priced 58 1281707945372579328 97949670826295424 24 599 pick10 :=
  priced_join (by decide +kernel) seg51_0 seg51_1 seg51_2 seg51_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
