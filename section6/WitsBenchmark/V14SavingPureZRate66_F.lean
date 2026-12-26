/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate65_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg66_0 : portion (spread 60 1405781703722178304 22 589 pick13) 0 = 1898427972946446789111886310875697518014796003165279505795755521 := (Fast.portion_eq 60 1405781703722178304 22 589 pick13 0).trans (by decide +kernel)
theorem seg66_1 : portion (spread 60 1405781703722178304 22 589 pick13) 500 = 36182502841913947554775886892279732928361420861059689522805769484 := (Fast.portion_eq 60 1405781703722178304 22 589 pick13 500).trans (by decide +kernel)
theorem seg66_2 : portion (spread 60 1405781703722178304 22 589 pick13) 1000 = 545599906902922937270271413961072516892249545591663254190546 := (Fast.portion_eq 60 1405781703722178304 22 589 pick13 1000).trans (by decide +kernel)
theorem seg66_3 : portion (spread 60 1405781703722178304 22 589 pick13) 1500 = 5274416122675287562967659675430440770603783792604950 := (Fast.portion_eq 60 1405781703722178304 22 589 pick13 1500).trans (by decide +kernel)
theorem bill66 : Priced 60 1405781703722178304 87812442599483040 22 589 pick13 :=
  priced_join (by decide +kernel) seg66_0 seg66_1 seg66_2 seg66_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
