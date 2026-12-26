/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate16_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg17_0 : portion (spread 55 1121277343620967680 27 615 pick4) 0 = 1443662328153622369565618092711126706114912384993003723245385760 := (Fast.portion_eq 55 1121277343620967680 27 615 pick4 0).trans (by decide +kernel)
theorem seg17_1 : portion (spread 55 1121277343620967680 27 615 pick4) 500 = 48791194811992823694970145156224764191646032422733372640056045515 := (Fast.portion_eq 55 1121277343620967680 27 615 pick4 500).trans (by decide +kernel)
theorem seg17_2 : portion (spread 55 1121277343620967680 27 615 pick4) 1000 = 3223115072639969093797516697634537608045010456806339156979744 := (Fast.portion_eq 55 1121277343620967680 27 615 pick4 1000).trans (by decide +kernel)
theorem seg17_3 : portion (spread 55 1121277343620967680 27 615 pick4) 1500 = 106232101308698577073999004761458427102190426568791886 := (Fast.portion_eq 55 1121277343620967680 27 615 pick4 1500).trans (by decide +kernel)
theorem bill17 : Priced 55 1121277343620967680 115844239042155472 27 615 pick4 :=
  priced_join (by decide +kernel) seg17_0 seg17_1 seg17_2 seg17_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
