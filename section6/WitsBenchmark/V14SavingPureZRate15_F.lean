/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate14_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg15_0 : portion (spread 55 1245103327966859264 25 610 pick4) 0 = 1580597812279791262929013542569012390339114262073855152768780189 := (Fast.portion_eq 55 1245103327966859264 25 610 pick4 0).trans (by decide +kernel)
theorem seg15_1 : portion (spread 55 1245103327966859264 25 610 pick4) 500 = 48809766846123361161406375945570919979051286096155823968533971833 := (Fast.portion_eq 55 1245103327966859264 25 610 pick4 500).trans (by decide +kernel)
theorem seg15_2 : portion (spread 55 1245103327966859264 25 610 pick4) 1000 = 2971582086598138338102289707086564728524771433737975008530314 := (Fast.portion_eq 55 1245103327966859264 25 610 pick4 1000).trans (by decide +kernel)
theorem seg15_3 : portion (spread 55 1245103327966859264 25 610 pick4) 1500 = 97941801706114939622584917691434374581067330480547763 := (Fast.portion_eq 55 1245103327966859264 25 610 pick4 1500).trans (by decide +kernel)
theorem bill15 : Priced 55 1245103327966859264 116202004386120064 25 610 pick4 :=
  priced_join (by decide +kernel) seg15_0 seg15_1 seg15_2 seg15_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
