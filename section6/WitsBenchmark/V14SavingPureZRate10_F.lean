/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate09_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick3 (i : Nat) : Nat × Nat := if 745 ≤ i then (745, 1333059403784853248) else if 720 ≤ i then (720, 2618172627960553472) else if 645 ≤ i then (645, 19835566301641867264) else if 635 ≤ i then (635, 26114131489484718080) else (625, 34380055153422811136)

theorem seg10_0 : portion (spread 54 918552259682727040 31 630 pick3) 0 = 1171614913254538448239327728162481064358459902921657243448328995 := (Fast.portion_eq 54 918552259682727040 31 630 pick3 0).trans (by decide +kernel)
theorem seg10_1 : portion (spread 54 918552259682727040 31 630 pick3) 500 = 56877223613832114565922866586982693763978042706184462228141127794 := (Fast.portion_eq 54 918552259682727040 31 630 pick3 500).trans (by decide +kernel)
theorem seg10_2 : portion (spread 54 918552259682727040 31 630 pick3) 1000 = 6016159072734883533334737880641835355555552130008995358095509 := (Fast.portion_eq 54 918552259682727040 31 630 pick3 1000).trans (by decide +kernel)
theorem seg10_3 : portion (spread 54 918552259682727040 31 630 pick3) 1500 = 253316257941118761857394535051037558891995158160820675 := (Fast.portion_eq 54 918552259682727040 31 630 pick3 1500).trans (by decide +kernel)
theorem bill10 : Priced 54 918552259682727040 133868954887821152 31 630 pick3 :=
  priced_join (by decide +kernel) seg10_0 seg10_1 seg10_2 seg10_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
