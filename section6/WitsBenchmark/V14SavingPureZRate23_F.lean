/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate22_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg23_0 : portion (spread 55 1121277343620967680 27 616 pick5) 0 = 1443662328153622369565618092711126706114912384993003723245385760 := (Fast.portion_eq 55 1121277343620967680 27 616 pick5 0).trans (by decide +kernel)
theorem seg23_1 : portion (spread 55 1121277343620967680 27 616 pick5) 500 = 51597364302345371015143075554409620111459469317211860844422591427 := (Fast.portion_eq 55 1121277343620967680 27 616 pick5 500).trans (by decide +kernel)
theorem seg23_2 : portion (spread 55 1121277343620967680 27 616 pick5) 1000 = 3517849389683269198056138469633750496113435777780198861426836 := (Fast.portion_eq 55 1121277343620967680 27 616 pick5 1000).trans (by decide +kernel)
theorem seg23_3 : portion (spread 55 1121277343620967680 27 616 pick5) 1500 = 115946205209219686981893227936939932783719841058632608 := (Fast.portion_eq 55 1121277343620967680 27 616 pick5 1500).trans (by decide +kernel)
theorem bill23 : Priced 55 1121277343620967680 122315504955291472 27 616 pick5 :=
  priced_join (by decide +kernel) seg23_0 seg23_1 seg23_2 seg23_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
