/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate25_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick7 (i : Nat) : Nat × Nat := if 640 ≤ i then (640, 14694548933794314240) else if 625 ≤ i then (625, 22476641270411059200) else if 620 ≤ i then (620, 26114131489484718080) else if 605 ≤ i then (605, 39943925344143081472) else if 600 ≤ i then (600, 46408220253809614848) else (595, 53918659434933338112)

theorem seg26_0 : portion (spread 56 1607360706023186944 20 596 pick7) 0 = 1939209270306607355094207665881895954587311260445684845422370108 := (Fast.portion_eq 56 1607360706023186944 20 596 pick7 0).trans (by decide +kernel)
theorem seg26_1 : portion (spread 56 1607360706023186944 20 596 pick7) 500 = 44531518161495504239078334625046754456634668836768057631553996805 := (Fast.portion_eq 56 1607360706023186944 20 596 pick7 500).trans (by decide +kernel)
theorem seg26_2 : portion (spread 56 1607360706023186944 20 596 pick7) 1000 = 1712775625406972547212533533457632702013121353177099392219851 := (Fast.portion_eq 56 1607360706023186944 20 596 pick7 1000).trans (by decide +kernel)
theorem seg26_3 : portion (spread 56 1607360706023186944 20 596 pick7) 1500 = 44182988150210535601482380119388473080846549384207374 := (Fast.portion_eq 56 1607360706023186944 20 596 pick7 1500).trans (by decide +kernel)
theorem bill26 : Priced 56 1607360706023186944 107160457217900352 20 596 pick7 :=
  priced_join (by decide +kernel) seg26_0 seg26_1 seg26_2 seg26_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
