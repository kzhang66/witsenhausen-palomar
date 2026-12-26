/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate61_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick13 (i : Nat) : Nat × Nat := if 665 ≤ i then (665, 4106112036146022400) else if 600 ≤ i then (600, 28860578672974147584) else (580, 53918659434933338112)

theorem seg62_0 : portion (spread 60 1744719016845156352 18 580 pick13) 0 = 2178097252545060284702783649407040453541633036753054746152388286 := (Fast.portion_eq 60 1744719016845156352 18 580 pick13 0).trans (by decide +kernel)
theorem seg62_1 : portion (spread 60 1744719016845156352 18 580 pick13) 500 = 34767195499618314823879003375353474896230963747968022915426562948 := (Fast.portion_eq 60 1744719016845156352 18 580 pick13 500).trans (by decide +kernel)
theorem seg62_2 : portion (spread 60 1744719016845156352 18 580 pick13) 1000 = 442842790304528483483651833504037409666250786586065590177939 := (Fast.portion_eq 60 1744719016845156352 18 580 pick13 1000).trans (by decide +kernel)
theorem seg62_3 : portion (spread 60 1744719016845156352 18 580 pick13) 1500 = 4281045465742182181330703431475033250195504420411377 := (Fast.portion_eq 60 1744719016845156352 18 580 pick13 1500).trans (by decide +kernel)
theorem bill62 : Priced 60 1744719016845156352 85193141401272512 18 580 pick13 :=
  priced_join (by decide +kernel) seg62_0 seg62_1 seg62_2 seg62_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
