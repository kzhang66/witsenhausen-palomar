/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPurePieces

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick0 (i : Nat) : Nat × Nat := if 700 ≤ i then (700, 4425913085519239168) else if 650 ≤ i then (650, 16651105392848910336) else if 635 ≤ i then (635, 24840530268079804416) else if 625 ≤ i then (625, 32703320077895979008) else (615, 43054924052578582528)

theorem seg0_0 : portion (spread 53 1201707570599881472 26 618 pick0) 0 = 1481626851387267781571257936459855234951741732782143153355377719 := (Fast.portion_eq 53 1201707570599881472 26 618 pick0 0).trans (by decide +kernel)
theorem seg0_1 : portion (spread 53 1201707570599881472 26 618 pick0) 500 = 55272547686883854622110126815652904651634727192139109679500675686 := (Fast.portion_eq 53 1201707570599881472 26 618 pick0 500).trans (by decide +kernel)
theorem seg0_2 : portion (spread 53 1201707570599881472 26 618 pick0) 1000 = 5711064570294540095999765473931153741945369917271555977414239 := (Fast.portion_eq 53 1201707570599881472 26 618 pick0 1000).trans (by decide +kernel)
theorem seg0_3 : portion (spread 53 1201707570599881472 26 618 pick0) 1500 = 307163304205413067971947902048659744309076141347012846 := (Fast.portion_eq 53 1201707570599881472 26 618 pick0 1500).trans (by decide +kernel)
theorem bill0 : Priced 53 1201707570599881472 130882383020095440 26 618 pick0 :=
  priced_join (by decide +kernel) seg0_0 seg0_1 seg0_2 seg0_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
