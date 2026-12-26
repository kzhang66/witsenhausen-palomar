/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate47_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg48_0 : portion (spread 58 1504173414122322688 21 593 pick10) 0 = 1921490423105635335302212524235393755676559452626074523880728484 := (Fast.portion_eq 58 1504173414122322688 21 593 pick10 0).trans (by decide +kernel)
theorem seg48_1 : portion (spread 58 1504173414122322688 21 593 pick10) 500 = 40211175358409786652703385135420493131073537660730763759462869005 := (Fast.portion_eq 58 1504173414122322688 21 593 pick10 500).trans (by decide +kernel)
theorem seg48_2 : portion (spread 58 1504173414122322688 21 593 pick10) 1000 = 970312101003410592561095361578994126950650078403014743892089 := (Fast.portion_eq 58 1504173414122322688 21 593 pick10 1000).trans (by decide +kernel)
theorem seg48_3 : portion (spread 58 1504173414122322688 21 593 pick10) 1500 = 15326537363491766526738887857093826841926518634884806 := (Fast.portion_eq 58 1504173414122322688 21 593 pick10 1500).trans (by decide +kernel)
theorem bill48 : Priced 58 1504173414122322688 97155971375418704 21 593 pick10 :=
  priced_join (by decide +kernel) seg48_0 seg48_1 seg48_2 seg48_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
