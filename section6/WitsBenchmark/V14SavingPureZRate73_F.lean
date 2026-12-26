/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate72_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg73_0 : portion (spread 62 1545880298871802880 20 580 pick16) 0 = 2102554685323083381201057903887435574206552127587709331617237938 := (Fast.portion_eq 62 1545880298871802880 20 580 pick16 0).trans (by decide +kernel)
theorem seg73_1 : portion (spread 62 1545880298871802880 20 580 pick16) 500 = 31909993582160178566497385168323342505958601827054658200339164113 := (Fast.portion_eq 62 1545880298871802880 20 580 pick16 500).trans (by decide +kernel)
theorem seg73_2 : portion (spread 62 1545880298871802880 20 580 pick16) 1000 = 260692274193079740882698115145808439077579613151225632190027 := (Fast.portion_eq 62 1545880298871802880 20 580 pick16 1000).trans (by decide +kernel)
theorem seg73_3 : portion (spread 62 1545880298871802880 20 580 pick16) 1500 = 1541703574217547353544457708953235742426369565058576 := (Fast.portion_eq 62 1545880298871802880 20 580 pick16 1500).trans (by decide +kernel)
theorem bill73 : Priced 62 1545880298871802880 78430503607496416 20 580 pick16 :=
  priced_join (by decide +kernel) seg73_0 seg73_1 seg73_2 seg73_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
