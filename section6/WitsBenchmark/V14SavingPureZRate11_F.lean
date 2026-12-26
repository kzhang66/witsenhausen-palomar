/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate10_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick4 (i : Nat) : Nat × Nat := if 825 ≤ i then (825, 104087499126013776) else if 705 ≤ i then (705, 2822086779957936640) else if 655 ≤ i then (655, 11161569733475067904) else if 645 ≤ i then (645, 14694548933794314240) else if 635 ≤ i then (635, 19345824424687734784) else if 625 ≤ i then (625, 25469371285705666560) else if 610 ≤ i then (610, 38957706313461530624) else if 605 ≤ i then (605, 45262397213133307904) else (600, 52587402990182850560)

theorem seg11_0 : portion (spread 55 1535288821737794304 21 601 pick4) 0 = 1851397942938177778767922120324125709728236356068570462318773358 := (Fast.portion_eq 55 1535288821737794304 21 601 pick4 0).trans (by decide +kernel)
theorem seg11_1 : portion (spread 55 1535288821737794304 21 601 pick4) 500 = 47837163355218482309034337691363637351431622981591585603984484209 := (Fast.portion_eq 55 1535288821737794304 21 601 pick4 500).trans (by decide +kernel)
theorem seg11_2 : portion (spread 55 1535288821737794304 21 601 pick4) 1000 = 2474652864322384708406410121542299659660111835507156567886474 := (Fast.portion_eq 55 1535288821737794304 21 601 pick4 1000).trans (by decide +kernel)
theorem seg11_3 : portion (spread 55 1535288821737794304 21 601 pick4) 1500 = 81563404930353340579384304474844292320961737238270518 := (Fast.portion_eq 55 1535288821737794304 21 601 pick4 1500).trans (by decide +kernel)
theorem bill11 : Priced 55 1535288821737794304 114582149004672448 21 601 pick4 :=
  priced_join (by decide +kernel) seg11_0 seg11_1 seg11_2 seg11_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
