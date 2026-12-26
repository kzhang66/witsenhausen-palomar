/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoObsBlock61

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem blockBill64 : inspectAll (fun n => obsCheck (64+n)) 3 = true := BW.Geo.obs_of (by decide +kernel)

theorem obsProof67 (n : ℕ) (hn : n < 67) : obsCheck n = true := by
  rcases lt_or_ge n 64 with h|h
  · exact obsProof64 n h
  have ht := inspect_spec (fun m => obsCheck (64+m)) blockBill64 (by omega : n-64 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
