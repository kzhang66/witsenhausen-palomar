/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate06_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick2 (i : Nat) : Nat × Nat := if 790 ≤ i then (790, 363301069534347584) else if 715 ≤ i then (715, 2752409209097459200) else if 640 ≤ i then (640, 20852557533163589632) else if 630 ≤ i then (630, 27453031641859588096) else if 620 ≤ i then (620, 36142758274618159104) else (615, 41991894190096736256)

theorem seg7_0 : portion (spread 54 1191595923503870464 26 617 pick2) 0 = 1496526666306299428904001259983661572534281442716289506861791009 := (Fast.portion_eq 54 1191595923503870464 26 617 pick2 0).trans (by decide +kernel)
theorem seg7_1 : portion (spread 54 1191595923503870464 26 617 pick2) 500 = 54865714412121279658005243669541726059337580408357377657986256130 := (Fast.portion_eq 54 1191595923503870464 26 617 pick2 500).trans (by decide +kernel)
theorem seg7_2 : portion (spread 54 1191595923503870464 26 617 pick2) 1000 = 4584561779352439853151756821874328087054502966139407708897211 := (Fast.portion_eq 54 1191595923503870464 26 617 pick2 1000).trans (by decide +kernel)
theorem seg7_3 : portion (spread 54 1191595923503870464 26 617 pick2) 1500 = 193038606587045425871342422544025512691541881121853815 := (Fast.portion_eq 54 1191595923503870464 26 617 pick2 1500).trans (by decide +kernel)
theorem bill7 : Priced 54 1191595923503870464 129976048451867696 26 617 pick2 :=
  priced_join (by decide +kernel) seg7_0 seg7_1 seg7_2 seg7_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
