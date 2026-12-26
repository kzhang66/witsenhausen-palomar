/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate41_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick9 (i : Nat) : Nat × Nat := if 790 ≤ i then (790, 262494960345978752) else if 740 ≤ i then (740, 1064469554491918080) else if 640 ≤ i then (640, 17504825822210015232) else if 625 ≤ i then (625, 26775213875526975488) else if 620 ≤ i then (620, 31108360336966164480) else if 615 ≤ i then (615, 36142758274618159104) else if 610 ≤ i then (610, 41991894190096736256) else if 605 ≤ i then (605, 48787620587079729152) else (600, 56683128219292205056)

theorem seg42_0 : portion (spread 56 1446567517526958336 22 604 pick9) 0 = 1806543641615404528391645060162055011346819177684030229691502554 := (Fast.portion_eq 56 1446567517526958336 22 604 pick9 0).trans (by decide +kernel)
theorem seg42_1 : portion (spread 56 1446567517526958336 22 604 pick9) 500 = 50855194454540244264310298409978601082984645095317381582855346546 := (Fast.portion_eq 56 1446567517526958336 22 604 pick9 500).trans (by decide +kernel)
theorem seg42_2 : portion (spread 56 1446567517526958336 22 604 pick9) 1000 = 2253968542318757755724544770354665890615772097409217286096921 := (Fast.portion_eq 56 1446567517526958336 22 604 pick9 1000).trans (by decide +kernel)
theorem seg42_3 : portion (spread 56 1446567517526958336 22 604 pick9) 1500 = 58143518446499349169878504469532707234775011887464651 := (Fast.portion_eq 56 1446567517526958336 22 604 pick9 1500).trans (by decide +kernel)
theorem bill42 : Priced 56 1446567517526958336 121437434368646944 22 604 pick9 :=
  priced_join (by decide +kernel) seg42_0 seg42_1 seg42_2 seg42_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
