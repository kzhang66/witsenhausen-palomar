/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate30_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg31_0 : portion (spread 56 1235027850482434816 25 607 pick7) 0 = 1597663677393295456212864152535657718145352745671692677548385928 := (Fast.portion_eq 56 1235027850482434816 25 607 pick7 0).trans (by decide +kernel)
theorem seg31_1 : portion (spread 56 1235027850482434816 25 607 pick7) 500 = 45825510104651579739753318652112671389223598065990861602977029886 := (Fast.portion_eq 56 1235027850482434816 25 607 pick7 500).trans (by decide +kernel)
theorem seg31_2 : portion (spread 56 1235027850482434816 25 607 pick7) 1000 = 2163846397316410567176861304685019286400338555844915181897543 := (Fast.portion_eq 56 1235027850482434816 25 607 pick7 1000).trans (by decide +kernel)
theorem seg31_3 : portion (spread 56 1235027850482434816 25 607 pick7) 1500 = 55818785777441000803058393793245654884498649194152521 := (Fast.portion_eq 56 1235027850482434816 25 607 pick7 1500).trans (by decide +kernel)
theorem bill31 : Priced 56 1235027850482434816 109358265535476128 25 607 pick7 :=
  priced_join (by decide +kernel) seg31_0 seg31_1 seg31_2 seg31_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
