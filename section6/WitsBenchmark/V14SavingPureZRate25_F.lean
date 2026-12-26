/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate24_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick6 (i : Nat) : Nat × Nat := if 735 ≤ i then (735, 1473258485130241792) else if 695 ≤ i then (695, 4425913085519239168) else if 675 ≤ i then (675, 7671227212295400448) else (625, 30340292183584948224)

theorem seg25_0 : portion (spread 55 909344308607899392 31 627 pick6) 0 = 1181877603908782977919123968210795204313654703869934014046784976 := (Fast.portion_eq 55 909344308607899392 31 627 pick6 0).trans (by decide +kernel)
theorem seg25_1 : portion (spread 55 909344308607899392 31 627 pick6) 500 = 53427396290083992964726504234868157017161530438284123584532658193 := (Fast.portion_eq 55 909344308607899392 31 627 pick6 500).trans (by decide +kernel)
theorem seg25_2 : portion (spread 55 909344308607899392 31 627 pick6) 1000 = 4446125874729259831992247251404396942907529764437546561336960 := (Fast.portion_eq 55 909344308607899392 31 627 pick6 1000).trans (by decide +kernel)
theorem seg25_3 : portion (spread 55 909344308607899392 31 627 pick6) 1500 = 146541037719089947647503898366475222673302737115612426 := (Fast.portion_eq 55 909344308607899392 31 627 pick6 1500).trans (by decide +kernel)
theorem bill25 : Priced 55 909344308607899392 125934238573091376 31 627 pick6 :=
  priced_join (by decide +kernel) seg25_0 seg25_1 seg25_2 seg25_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
