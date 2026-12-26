/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoObsBlock19

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem blockBill22 : inspectAll (fun n => obsCheck (22+n)) 3 = true := BW.Geo.obs_of (by decide +kernel)

theorem obsProof25 (n : ℕ) (hn : n < 25) : obsCheck n = true := by
  rcases lt_or_ge n 22 with h|h
  · exact obsProof22 n h
  have ht := inspect_spec (fun m => obsCheck (22+m)) blockBill22 (by omega : n-22 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
