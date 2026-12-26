/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate62_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg63_0 : portion (spread 60 1653002813383303680 19 583 pick13) 0 = 2113129054172134468768121550407295161898434719217680744264535891 := (Fast.portion_eq 60 1653002813383303680 19 583 pick13 0).trans (by decide +kernel)
theorem seg63_1 : portion (spread 60 1653002813383303680 19 583 pick13) 500 = 35264726998565453117967504811555246636650297187433525929155154583 := (Fast.portion_eq 60 1653002813383303680 19 583 pick13 500).trans (by decide +kernel)
theorem seg63_2 : portion (spread 60 1653002813383303680 19 583 pick13) 1000 = 468383852685878598531921381300204869283894226204788566637902 := (Fast.portion_eq 60 1653002813383303680 19 583 pick13 1000).trans (by decide +kernel)
theorem seg63_3 : portion (spread 60 1653002813383303680 19 583 pick13) 1500 = 4527955383835620650384063782906338543364350374017444 := (Fast.portion_eq 60 1653002813383303680 19 583 pick13 1500).trans (by decide +kernel)
theorem bill63 : Priced 60 1653002813383303680 86190738649788480 19 583 pick13 :=
  priced_join (by decide +kernel) seg63_0 seg63_1 seg63_2 seg63_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
