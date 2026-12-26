/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate51_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg52_0 : portion (spread 58 1215120830506015744 25 602 pick10) 0 = 1633443707892351558440331824267251096105494764317111562807137003 := (Fast.portion_eq 58 1215120830506015744 25 602 pick10 0).trans (by decide +kernel)
theorem seg52_1 : portion (spread 58 1215120830506015744 25 602 pick10) 500 = 40794446870664677544510781222823686295492763910911286070896804179 := (Fast.portion_eq 58 1215120830506015744 25 602 pick10 500).trans (by decide +kernel)
theorem seg52_2 : portion (spread 58 1215120830506015744 25 602 pick10) 1000 = 1164661160878874180422518848632458733839125428344004941283427 := (Fast.portion_eq 58 1215120830506015744 25 602 pick10 1000).trans (by decide +kernel)
theorem seg52_3 : portion (spread 58 1215120830506015744 25 602 pick10) 1500 = 18396359280191573971781615233255829854582164103698159 := (Fast.portion_eq 58 1215120830506015744 25 602 pick10 1500).trans (by decide +kernel)
theorem bill52 : Priced 58 1215120830506015744 97837622716843536 25 602 pick10 :=
  priced_join (by decide +kernel) seg52_0 seg52_1 seg52_2 seg52_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
