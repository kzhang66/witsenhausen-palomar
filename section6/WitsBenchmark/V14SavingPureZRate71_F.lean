/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate70_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick16 (i : Nat) : Nat × Nat := if 635 ≤ i then (635, 7671227212295400448) else if 610 ≤ i then (610, 16651105392848910336) else if 595 ≤ i then (595, 26775213875526975488) else if 580 ≤ i then (580, 43054924052578582528) else (575, 51289015384148770816)

theorem seg71_0 : portion (spread 62 1724424757273088768 18 575 pick16) 0 = 2244284845603937152022607130761298867665361524426474999134978019 := (Fast.portion_eq 62 1724424757273088768 18 575 pick16 0).trans (by decide +kernel)
theorem seg71_1 : portion (spread 62 1724424757273088768 18 575 pick16) 500 = 31183121074357048865456534463613775258236607965923691992681112343 := (Fast.portion_eq 62 1724424757273088768 18 575 pick16 500).trans (by decide +kernel)
theorem seg71_2 : portion (spread 62 1724424757273088768 18 575 pick16) 1000 = 233713631849206852426120152939361975838030664358298901088409 := (Fast.portion_eq 62 1724424757273088768 18 575 pick16 1000).trans (by decide +kernel)
theorem seg71_3 : portion (spread 62 1724424757273088768 18 575 pick16) 1500 = 1382155181071756213088805568629265102409419727917084 := (Fast.portion_eq 62 1724424757273088768 18 575 pick16 1500).trans (by decide +kernel)
theorem bill71 : Priced 62 1724424757273088768 77080964423233152 18 575 pick16 :=
  priced_join (by decide +kernel) seg71_0 seg71_1 seg71_2 seg71_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
