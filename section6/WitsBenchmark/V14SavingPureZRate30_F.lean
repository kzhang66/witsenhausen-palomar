/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate29_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg30_0 : portion (spread 56 1301859361699071488 24 605 pick7) 0 = 1667784832992596658003006208139799959310764043825191157196028422 := (Fast.portion_eq 56 1301859361699071488 24 605 pick7 0).trans (by decide +kernel)
theorem seg30_1 : portion (spread 56 1301859361699071488 24 605 pick7) 500 = 45742927547512376650936850391555879411160669327820369266894726441 := (Fast.portion_eq 56 1301859361699071488 24 605 pick7 500).trans (by decide +kernel)
theorem seg30_2 : portion (spread 56 1301859361699071488 24 605 pick7) 1000 = 2072900126893019531259418913812981894492785679877602265882125 := (Fast.portion_eq 56 1301859361699071488 24 605 pick7 1000).trans (by decide +kernel)
theorem seg30_3 : portion (spread 56 1301859361699071488 24 605 pick7) 1500 = 53472744633123337118247184743367241102840485368684795 := (Fast.portion_eq 56 1301859361699071488 24 605 pick7 1500).trans (by decide +kernel)
theorem bill30 : Priced 56 1301859361699071488 109329206499853408 24 605 pick7 :=
  priced_join (by decide +kernel) seg30_0 seg30_1 seg30_2 seg30_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
