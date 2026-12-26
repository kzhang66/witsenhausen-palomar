/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate71_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg72_0 : portion (spread 62 1632713771349906432 19 577 pick16) 0 = 2175366380812828470013421918892221347086835145489038439681680054 := (Fast.portion_eq 62 1632713771349906432 19 577 pick16 0).trans (by decide +kernel)
theorem seg72_1 : portion (spread 62 1632713771349906432 19 577 pick16) 500 = 31594190555162346729489914200786827746814371932657612569134073033 := (Fast.portion_eq 62 1632713771349906432 19 577 pick16 500).trans (by decide +kernel)
theorem seg72_2 : portion (spread 62 1632713771349906432 19 577 pick16) 1000 = 247177691214729800098695907853410393464637628160014757452561 := (Fast.portion_eq 62 1632713771349906432 19 577 pick16 1000).trans (by decide +kernel)
theorem seg72_3 : portion (spread 62 1632713771349906432 19 577 pick16) 1500 = 1461779987763428053660102723888799294107902519219841 := (Fast.portion_eq 62 1632713771349906432 19 577 pick16 1500).trans (by decide +kernel)
theorem bill72 : Priced 62 1632713771349906432 77870057289772320 19 577 pick16 :=
  priced_join (by decide +kernel) seg72_0 seg72_1 seg72_2 seg72_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
