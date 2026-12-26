/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoObsBlock34

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem blockBill37 : inspectAll (fun n => obsCheck (37+n)) 3 = true := BW.Geo.obs_of (by decide +kernel)

theorem obsProof40 (n : ℕ) (hn : n < 40) : obsCheck n = true := by
  rcases lt_or_ge n 37 with h|h
  · exact obsProof37 n h
  have ht := inspect_spec (fun m => obsCheck (37+m)) blockBill37 (by omega : n-37 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
