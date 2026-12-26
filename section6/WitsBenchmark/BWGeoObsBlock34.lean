/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoObsBlock31

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem blockBill34 : inspectAll (fun n => obsCheck (34+n)) 3 = true := BW.Geo.obs_of (by decide +kernel)

theorem obsProof37 (n : ℕ) (hn : n < 37) : obsCheck n = true := by
  rcases lt_or_ge n 34 with h|h
  · exact obsProof34 n h
  have ht := inspect_spec (fun m => obsCheck (34+m)) blockBill34 (by omega : n-34 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
