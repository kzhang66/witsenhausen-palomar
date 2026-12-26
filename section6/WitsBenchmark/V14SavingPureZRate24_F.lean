/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate23_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg24_0 : portion (spread 55 1064061852015823872 28 618 pick5) 0 = 1376289705025546136422894973559363731825952865666528565244627956 := (Fast.portion_eq 55 1064061852015823872 28 618 pick5 0).trans (by decide +kernel)
theorem seg24_1 : portion (spread 55 1064061852015823872 28 618 pick5) 500 = 51455135838774284302196573695707253201388716853604996041393390836 := (Fast.portion_eq 55 1064061852015823872 28 618 pick5 500).trans (by decide +kernel)
theorem seg24_2 : portion (spread 55 1064061852015823872 28 618 pick5) 1000 = 3655953902670423399327695508087876750543477683056891068218525 := (Fast.portion_eq 55 1064061852015823872 28 618 pick5 1000).trans (by decide +kernel)
theorem seg24_3 : portion (spread 55 1064061852015823872 28 618 pick5) 1500 = 120497983429495406556412943305392697314356902138999513 := (Fast.portion_eq 55 1064061852015823872 28 618 pick5 1500).trans (by decide +kernel)
theorem bill24 : Priced 55 1064061852015823872 121832631494285568 28 618 pick5 :=
  priced_join (by decide +kernel) seg24_0 seg24_1 seg24_2 seg24_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
