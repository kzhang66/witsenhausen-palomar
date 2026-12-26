/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate69_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick15 (i : Nat) : Nat × Nat := if 725 ≤ i then (725, 808541399613594112) else if 700 ≤ i then (700, 1711682156414148096) else if 680 ≤ i then (680, 3118888237495450112) else if 650 ≤ i then (650, 7671227212295400448) else if 630 ≤ i then (630, 13977887325590984704) else if 605 ≤ i then (605, 30340292183584948224) else if 600 ≤ i then (600, 35250390393271361536) else (590, 47583049942856073216)

theorem seg70_0 : portion (spread 60 1483780942270015744 21 590 pick15) 0 = 1972336515363606252919797878275295204449786049624415674577965492 := (Fast.portion_eq 60 1483780942270015744 21 590 pick15 0).trans (by decide +kernel)
theorem seg70_1 : portion (spread 60 1483780942270015744 21 590 pick15) 500 = 40389559936308197607317434324960331044702101987723017974257936243 := (Fast.portion_eq 60 1483780942270015744 21 590 pick15 500).trans (by decide +kernel)
theorem seg70_2 : portion (spread 60 1483780942270015744 21 590 pick15) 1000 = 619165409961376068263361288070311737793216818232439288593420 := (Fast.portion_eq 60 1483780942270015744 21 590 pick15 1000).trans (by decide +kernel)
theorem seg70_3 : portion (spread 60 1483780942270015744 21 590 pick15) 1500 = 5985584238140630902916153692833630889358823100220459 := (Fast.portion_eq 60 1483780942270015744 21 590 pick15 1500).trans (by decide +kernel)
theorem bill70 : Priced 60 1483780942270015744 97683731624266064 21 590 pick15 :=
  priced_join (by decide +kernel) seg70_0 seg70_1 seg70_2 seg70_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
