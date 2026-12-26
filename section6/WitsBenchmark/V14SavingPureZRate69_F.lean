/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate68_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg69_0 : portion (spread 60 1405781703722178304 22 591 pick14) 0 = 1898427972946446789111886310875697518014796003165279505795755521 := (Fast.portion_eq 60 1405781703722178304 22 591 pick14 0).trans (by decide +kernel)
theorem seg69_1 : portion (spread 60 1405781703722178304 22 591 pick14) 500 = 38454819700046938043459647984746691191347442306983767368960820088 := (Fast.portion_eq 60 1405781703722178304 22 591 pick14 500).trans (by decide +kernel)
theorem seg69_2 : portion (spread 60 1405781703722178304 22 591 pick14) 1000 = 602981372969917918365889764285112107264959694679251992700671 := (Fast.portion_eq 60 1405781703722178304 22 591 pick14 1000).trans (by decide +kernel)
theorem seg69_3 : portion (spread 60 1405781703722178304 22 591 pick14) 1500 = 5829131308349971618233477350723758899782879457505289 := (Fast.portion_eq 60 1405781703722178304 22 591 pick14 1500).trans (by decide +kernel)
theorem bill69 : Priced 60 1405781703722178304 93052180854235648 22 591 pick14 :=
  priced_join (by decide +kernel) seg69_0 seg69_1 seg69_2 seg69_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
