/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate57_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg58_0 : portion (spread 58 1281707945372579328 24 601 pick11) 0 = 1706316086824281718703828238807739563115688388554977028450138794 := (Fast.portion_eq 58 1281707945372579328 24 601 pick11 0).trans (by decide +kernel)
theorem seg58_1 : portion (spread 58 1281707945372579328 24 601 pick11) 500 = 43253430073248419853856789087158214730348378906133531002559957878 := (Fast.portion_eq 58 1281707945372579328 24 601 pick11 500).trans (by decide +kernel)
theorem seg58_2 : portion (spread 58 1281707945372579328 24 601 pick11) 1000 = 1220867347095345759965006407756229860912580193270721979301094 := (Fast.portion_eq 58 1281707945372579328 24 601 pick11 1000).trans (by decide +kernel)
theorem seg58_3 : portion (spread 58 1281707945372579328 24 601 pick11) 1500 = 19284153601079823403464545023724831850846821932745541 := (Fast.portion_eq 58 1281707945372579328 24 601 pick11 1500).trans (by decide +kernel)
theorem bill58 : Priced 58 1281707945372579328 103675698520315152 24 601 pick11 :=
  priced_join (by decide +kernel) seg58_0 seg58_1 seg58_2 seg58_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
