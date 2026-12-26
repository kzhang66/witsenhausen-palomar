/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoObsBlock67

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem blockBill70 : inspectAll (fun n => obsCheck (70+n)) 3 = true := BW.Geo.obs_of (by decide +kernel)

theorem obsProof73 (n : ℕ) (hn : n < 73) : obsCheck n = true := by
  rcases lt_or_ge n 70 with h|h
  · exact obsProof70 n h
  have ht := inspect_spec (fun m => obsCheck (70+m)) blockBill70 (by omega : n-70 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
