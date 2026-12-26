/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate55_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg56_0 : portion (spread 58 1426028803824740352 22 597 pick11) 0 = 1850944007865929305349012572831501482630593735049237647633576583 := (Fast.portion_eq 58 1426028803824740352 22 597 pick11 0).trans (by decide +kernel)
theorem seg56_1 : portion (spread 58 1426028803824740352 22 597 pick11) 500 = 42988307067733880554992902226322920354664325295469645480653772612 := (Fast.portion_eq 58 1426028803824740352 22 597 pick11 500).trans (by decide +kernel)
theorem seg56_2 : portion (spread 58 1426028803824740352 22 597 pick11) 1000 = 1114541373686304265519966319632756830619448205205543779150394 := (Fast.portion_eq 58 1426028803824740352 22 597 pick11 1000).trans (by decide +kernel)
theorem seg56_3 : portion (spread 58 1426028803824740352 22 597 pick11) 1500 = 17604693502621820656438946233571571090338517267771284 := (Fast.portion_eq 58 1426028803824740352 22 597 pick11 1500).trans (by decide +kernel)
theorem bill56 : Priced 58 1426028803824740352 103397380016863616 22 597 pick11 :=
  priced_join (by decide +kernel) seg56_0 seg56_1 seg56_2 seg56_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
