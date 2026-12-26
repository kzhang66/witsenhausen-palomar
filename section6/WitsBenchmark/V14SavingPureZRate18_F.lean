/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate17_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg18_0 : portion (spread 55 1064061852015823872 28 617 pick4) 0 = 1376289705025546136422894973559363731825952865666528565244627956 := (Fast.portion_eq 55 1064061852015823872 28 617 pick4 0).trans (by decide +kernel)
theorem seg18_1 : portion (spread 55 1064061852015823872 28 617 pick4) 500 = 48660944853190814809817177306382776321941460570629469864319221728 := (Fast.portion_eq 55 1064061852015823872 28 617 pick4 500).trans (by decide +kernel)
theorem seg18_2 : portion (spread 55 1064061852015823872 28 617 pick4) 1000 = 3349648692044815292388833905754300394159806472218693814789715 := (Fast.portion_eq 55 1064061852015823872 28 617 pick4 1000).trans (by decide +kernel)
theorem seg18_3 : portion (spread 55 1064061852015823872 28 617 pick4) 1500 = 110402526413667667838337003668993617396195809967864844 := (Fast.portion_eq 55 1064061852015823872 28 617 pick4 1500).trans (by decide +kernel)
theorem bill18 : Priced 55 1064061852015823872 115388959451953648 28 617 pick4 :=
  priced_join (by decide +kernel) seg18_0 seg18_1 seg18_2 seg18_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
