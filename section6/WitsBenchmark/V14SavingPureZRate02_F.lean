/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate01_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick1 (i : Nat) : Nat × Nat := if 720 ≤ i then (720, 2197843394126854912) else if 670 ≤ i then (670, 8478017220981061632) else if 645 ≤ i then (645, 16651105392848910336) else if 635 ≤ i then (635, 21921691020137619456) else if 625 ≤ i then (625, 28860578672974147584) else if 615 ≤ i then (615, 37995837117410041856) else (610, 44144864644128595968)

theorem seg2_0 : portion (spread 54 1322327604944745472 24 611 pick1) 0 = 1631613036564051143779395257372405251347628211470152354946470074 := (Fast.portion_eq 54 1322327604944745472 24 611 pick1 0).trans (by decide +kernel)
theorem seg2_1 : portion (spread 54 1322327604944745472 24 611 pick1) 500 = 51637324622780978060352005727396302100024697836135499875250973096 := (Fast.portion_eq 54 1322327604944745472 24 611 pick1 500).trans (by decide +kernel)
theorem seg2_2 : portion (spread 54 1322327604944745472 24 611 pick1) 1000 = 3850766790746054762193394870014640789821830759200503871598911 := (Fast.portion_eq 54 1322327604944745472 24 611 pick1 1000).trans (by decide +kernel)
theorem seg2_3 : portion (spread 54 1322327604944745472 24 611 pick1) 1500 = 162141777257464917444401078034410670848875758680679589 := (Fast.portion_eq 54 1322327604944745472 24 611 pick1 1500).trans (by decide +kernel)
theorem bill2 : Priced 54 1322327604944745472 122841453787050752 24 611 pick1 :=
  priced_join (by decide +kernel) seg2_0 seg2_1 seg2_2 seg2_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
