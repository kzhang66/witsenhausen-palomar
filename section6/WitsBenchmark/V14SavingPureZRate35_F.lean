/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate34_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick8 (i : Nat) : Nat × Nat := if 720 ≤ i then (720, 1711682156414148096) else if 645 ≤ i then (645, 13977887325590984704) else if 630 ≤ i then (630, 21380442540361457664) else if 615 ≤ i then (615, 32703320077895979008) else if 610 ≤ i then (610, 37995837117410041856) else if 605 ≤ i then (605, 44144864644128595968) else (600, 51289015384148770816)

theorem seg35_0 : portion (spread 56 1524846151676916480 21 600 pick8) 0 = 1873993564609171894069959257591646760410042211099976473661582438 := (Fast.portion_eq 56 1524846151676916480 21 600 pick8 0).trans (by decide +kernel)
theorem seg35_1 : portion (spread 56 1524846151676916480 21 600 pick8) 500 = 47686967520945582804499062377648014962059166099838650677056150643 := (Fast.portion_eq 56 1524846151676916480 21 600 pick8 500).trans (by decide +kernel)
theorem seg35_2 : portion (spread 56 1524846151676916480 21 600 pick8) 1000 = 1971985970736239597111512896233947311846211426545221532698944 := (Fast.portion_eq 56 1524846151676916480 21 600 pick8 1000).trans (by decide +kernel)
theorem seg35_3 : portion (spread 56 1524846151676916480 21 600 pick8) 1500 = 50869547735542327098964389449425445100181624767290585 := (Fast.portion_eq 56 1524846151676916480 21 600 pick8 1500).trans (by decide +kernel)
theorem bill35 : Priced 56 1524846151676916480 114286763875839808 21 600 pick8 :=
  priced_join (by decide +kernel) seg35_0 seg35_1 seg35_2 seg35_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
