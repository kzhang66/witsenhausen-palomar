/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate28_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg29_0 : portion (spread 56 1372307350786301184 23 603 pick7) 0 = 1737594901782518256853293284187946888202682087286097304914198764 := (Fast.portion_eq 56 1372307350786301184 23 603 pick7 0).trans (by decide +kernel)
theorem seg29_1 : portion (spread 56 1372307350786301184 23 603 pick7) 500 = 45585165432286418892319659199332441255544144678555884832368129324 := (Fast.portion_eq 56 1372307350786301184 23 603 pick7 500).trans (by decide +kernel)
theorem seg29_2 : portion (spread 56 1372307350786301184 23 603 pick7) 1000 = 1982319919099912271951120098360839106906239989746109415806636 := (Fast.portion_eq 56 1372307350786301184 23 603 pick7 1000).trans (by decide +kernel)
theorem seg29_3 : portion (spread 56 1372307350786301184 23 603 pick7) 1500 = 51136144298241595811495477811779401364893254860917247 := (Fast.portion_eq 56 1372307350786301184 23 603 pick7 1500).trans (by decide +kernel)
theorem bill29 : Priced 56 1372307350786301184 109126078732537472 23 603 pick7 :=
  priced_join (by decide +kernel) seg29_0 seg29_1 seg29_2 seg29_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
