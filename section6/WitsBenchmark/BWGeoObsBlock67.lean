/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoObsBlock64

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem blockBill67 : inspectAll (fun n => obsCheck (67+n)) 3 = true := BW.Geo.obs_of (by decide +kernel)

theorem obsProof70 (n : ℕ) (hn : n < 70) : obsCheck n = true := by
  rcases lt_or_ge n 67 with h|h
  · exact obsProof67 n h
  have ht := inspect_spec (fun m => obsCheck (67+m)) blockBill67 (by omega : n-67 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
