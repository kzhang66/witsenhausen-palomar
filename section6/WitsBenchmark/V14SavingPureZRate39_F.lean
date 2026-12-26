/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate38_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg39_0 : portion (spread 56 1235027850482434816 25 609 pick8) 0 = 1597663677393295456212864152535657718145352745671692677548385928 := (Fast.portion_eq 56 1235027850482434816 25 609 pick8 0).trans (by decide +kernel)
theorem seg39_1 : portion (spread 56 1235027850482434816 25 609 pick8) 500 = 48497060240861619092396513316848337299069289437251288424428038723 := (Fast.portion_eq 56 1235027850482434816 25 609 pick8 500).trans (by decide +kernel)
theorem seg39_2 : portion (spread 56 1235027850482434816 25 609 pick8) 1000 = 2367627724195239911379098424451401833519597366456246757892011 := (Fast.portion_eq 56 1235027850482434816 25 609 pick8 1000).trans (by decide +kernel)
theorem seg39_3 : portion (spread 56 1235027850482434816 25 609 pick8) 1500 = 61075479944504259738506222127797113964454374976550601 := (Fast.portion_eq 56 1235027850482434816 25 609 pick8 1500).trans (by decide +kernel)
theorem bill39 : Priced 56 1235027850482434816 115518910628637824 25 609 pick8 :=
  priced_join (by decide +kernel) seg39_0 seg39_1 seg39_2 seg39_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
