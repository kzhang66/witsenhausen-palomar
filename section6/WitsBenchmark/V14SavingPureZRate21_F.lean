/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate20_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg21_0 : portion (spread 55 1245103327966859264 25 612 pick5) 0 = 1580597812279791262929013542569012390339114262073855152768780189 := (Fast.portion_eq 55 1245103327966859264 25 612 pick5 0).trans (by decide +kernel)
theorem seg21_1 : portion (spread 55 1245103327966859264 25 612 pick5) 500 = 51667130122339214130192422707459057181382992330515055910558251867 := (Fast.portion_eq 55 1245103327966859264 25 612 pick5 500).trans (by decide +kernel)
theorem seg21_2 : portion (spread 55 1245103327966859264 25 612 pick5) 1000 = 3243314967636389234037136693682592583050497212843835547670864 := (Fast.portion_eq 55 1245103327966859264 25 612 pick5 1000).trans (by decide +kernel)
theorem seg21_3 : portion (spread 55 1245103327966859264 25 612 pick5) 1500 = 106897821838030636749350078786597861783043084798124774 := (Fast.portion_eq 55 1245103327966859264 25 612 pick5 1500).trans (by decide +kernel)
theorem bill21 : Priced 55 1245103327966859264 122791262094822160 25 612 pick5 :=
  priced_join (by decide +kernel) seg21_0 seg21_1 seg21_2 seg21_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
