/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoObsBlock04

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem blockBill7 : inspectAll (fun n => obsCheck (7+n)) 3 = true := BW.Geo.obs_of (by decide +kernel)

theorem obsProof10 (n : ℕ) (hn : n < 10) : obsCheck n = true := by
  rcases lt_or_ge n 7 with h|h
  · exact obsProof7 n h
  have ht := inspect_spec (fun m => obsCheck (7+m)) blockBill7 (by omega : n-7 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
