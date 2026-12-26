/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate48_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg49_0 : portion (spread 58 1426028803824740352 22 595 pick10) 0 = 1850944007865929305349012572831501482630593735049237647633576583 := (Fast.portion_eq 58 1426028803824740352 22 595 pick10 0).trans (by decide +kernel)
theorem seg49_1 : portion (spread 58 1426028803824740352 22 595 pick10) 500 = 40481883617044185359570022741322272637940582684567676547276677678 := (Fast.portion_eq 58 1426028803824740352 22 595 pick10 500).trans (by decide +kernel)
theorem seg49_2 : portion (spread 58 1426028803824740352 22 595 pick10) 1000 = 1018613522692576084368332911877528909106181987042639368208865 := (Fast.portion_eq 58 1426028803824740352 22 595 pick10 1000).trans (by decide +kernel)
theorem seg49_3 : portion (spread 58 1426028803824740352 22 595 pick10) 1500 = 16089478398671243383044592726376211990239924796556989 := (Fast.portion_eq 58 1426028803824740352 22 595 pick10 1500).trans (by decide +kernel)
theorem bill49 : Priced 58 1426028803824740352 97617739830363712 22 595 pick10 :=
  priced_join (by decide +kernel) seg49_0 seg49_1 seg49_2 seg49_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
