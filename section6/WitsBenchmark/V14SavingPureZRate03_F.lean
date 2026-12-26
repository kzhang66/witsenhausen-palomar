/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate02_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg3_0 : portion (spread 54 1255261002177676800 25 613 pick1) 0 = 1564048107015237132143850091067251040929893773999083841855580970 := (Fast.portion_eq 54 1255261002177676800 25 613 pick1 0).trans (by decide +kernel)
theorem seg3_1 : portion (spread 54 1255261002177676800 25 613 pick1) 500 = 51769138776940098732771614058676440165145217144245200327767417141 := (Fast.portion_eq 54 1255261002177676800 25 613 pick1 500).trans (by decide +kernel)
theorem seg3_2 : portion (spread 54 1255261002177676800 25 613 pick1) 1000 = 4020014175367800511048892507582955017119915985068891901322886 := (Fast.portion_eq 54 1255261002177676800 25 613 pick1 1000).trans (by decide +kernel)
theorem seg3_3 : portion (spread 54 1255261002177676800 25 613 pick1) 1500 = 169268074302624093219592456619954847454542415299349300 := (Fast.portion_eq 54 1255261002177676800 25 613 pick1 1500).trans (by decide +kernel)
theorem bill3 : Priced 54 1255261002177676800 122990107962542176 25 613 pick1 :=
  priced_join (by decide +kernel) seg3_0 seg3_1 seg3_2 seg3_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
