/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate26_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg27_0 : portion (spread 56 1524846151676916480 21 598 pick7) 0 = 1873993564609171894069959257591646760410042211099976473661582438 := (Fast.portion_eq 56 1524846151676916480 21 598 pick7 0).trans (by decide +kernel)
theorem seg27_1 : portion (spread 56 1524846151676916480 21 598 pick7) 500 = 44985806081477220878030631029578860263827253745968100324008129899 := (Fast.portion_eq 56 1524846151676916480 21 598 pick7 500).trans (by decide +kernel)
theorem seg27_2 : portion (spread 56 1524846151676916480 21 598 pick7) 1000 = 1802257672733695333015292106216669403651382097068972568046166 := (Fast.portion_eq 56 1524846151676916480 21 598 pick7 1000).trans (by decide +kernel)
theorem seg27_3 : portion (spread 56 1524846151676916480 21 598 pick7) 1500 = 46491266056785326954281849387518082947399008413304900 := (Fast.portion_eq 56 1524846151676916480 21 598 pick7 1500).trans (by decide +kernel)
theorem bill27 : Priced 56 1524846151676916480 108057918287011728 21 598 pick7 :=
  priced_join (by decide +kernel) seg27_0 seg27_1 seg27_2 seg27_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
