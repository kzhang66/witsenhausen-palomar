/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate18_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick5 (i : Nat) : Nat × Nat := if 780 ≤ i then (780, 391596464850482432) else if 690 ≤ i then (690, 4652834501878842368) else if 650 ≤ i then (650, 13977887325590984704) else if 640 ≤ i then (640, 18402317433984514048) else if 630 ≤ i then (630, 24227215390493036544) else if 615 ≤ i then (615, 37057716556412862464) else if 610 ≤ i then (610, 43054924052578582528) else (605, 50022685082328965120)

theorem seg19_0 : portion (spread 55 1382603783206339840 23 607 pick5) 0 = 1717869262511382170219667479740049911385022465273134037622527253 := (Fast.portion_eq 55 1382603783206339840 23 607 pick5 0).trans (by decide +kernel)
theorem seg19_1 : portion (spread 55 1382603783206339840 23 607 pick5) 500 = 51392170988767898131218202085304985408344284325498885542037468595 := (Fast.portion_eq 55 1382603783206339840 23 607 pick5 500).trans (by decide +kernel)
theorem seg19_2 : portion (spread 55 1382603783206339840 23 607 pick5) 1000 = 2971013274866199160880975412909462058979730139515146191787559 := (Fast.portion_eq 55 1382603783206339840 23 607 pick5 1000).trans (by decide +kernel)
theorem seg19_3 : portion (spread 55 1382603783206339840 23 607 pick5) 1500 = 97923002559321154969138587833849455607707031834890181 := (Fast.portion_eq 55 1382603783206339840 23 607 pick5 1500).trans (by decide +kernel)
theorem bill19 : Priced 55 1382603783206339840 122472917443460272 23 607 pick5 :=
  priced_join (by decide +kernel) seg19_0 seg19_1 seg19_2 seg19_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
