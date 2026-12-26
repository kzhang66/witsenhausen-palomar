/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate42_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg43_0 : portion (spread 56 1372307350786301184 23 606 pick9) 0 = 1737594901782518256853293284187946888202682087286097304914198764 := (Fast.portion_eq 56 1372307350786301184 23 606 pick9 0).trans (by decide +kernel)
theorem seg43_1 : portion (spread 56 1372307350786301184 23 606 pick9) 500 = 51087808674189710024120307981946370110325505333292278565508831259 := (Fast.portion_eq 56 1372307350786301184 23 606 pick9 500).trans (by decide +kernel)
theorem seg43_2 : portion (spread 56 1372307350786301184 23 606 pick9) 1000 = 2361436167156766475535338006510547629462723317545325739403229 := (Fast.portion_eq 56 1372307350786301184 23 606 pick9 1000).trans (by decide +kernel)
theorem seg43_3 : portion (spread 56 1372307350786301184 23 606 pick9) 1500 = 60915738426605603686399554672175932980078474727169992 := (Fast.portion_eq 56 1372307350786301184 23 606 pick9 1500).trans (by decide +kernel)
theorem bill43 : Priced 56 1372307350786301184 121815184366754096 23 606 pick9 :=
  priced_join (by decide +kernel) seg43_0 seg43_1 seg43_2 seg43_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
