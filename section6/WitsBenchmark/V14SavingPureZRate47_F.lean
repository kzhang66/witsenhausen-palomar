/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate46_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg47_0 : portion (spread 58 1586600252171068416 20 590 pick10) 0 = 1989889549130144236217336863439561551402158283495924096362503894 := (Fast.portion_eq 58 1586600252171068416 20 590 pick10 0).trans (by decide +kernel)
theorem seg47_1 : portion (spread 58 1586600252171068416 20 590 pick10) 500 = 39843906217539711148322745957299597605334360982432535238933301142 := (Fast.portion_eq 58 1586600252171068416 20 590 pick10 500).trans (by decide +kernel)
theorem seg47_2 : portion (spread 58 1586600252171068416 20 590 pick10) 1000 = 922201239189862751471634056816239862738837855713992823167715 := (Fast.portion_eq 58 1586600252171068416 20 590 pick10 1000).trans (by decide +kernel)
theorem seg47_3 : portion (spread 58 1586600252171068416 20 590 pick10) 1500 = 14566605957642580784208562157691292108755692801356595 := (Fast.portion_eq 58 1586600252171068416 20 590 pick10 1500).trans (by decide +kernel)
theorem bill47 : Priced 58 1586600252171068416 96466597812757392 20 590 pick10 :=
  priced_join (by decide +kernel) seg47_0 seg47_1 seg47_2 seg47_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
