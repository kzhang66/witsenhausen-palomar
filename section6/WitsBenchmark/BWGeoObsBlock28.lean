/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoObsBlock25

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem blockBill28 : inspectAll (fun n => obsCheck (28+n)) 3 = true := BW.Geo.obs_of (by decide +kernel)

theorem obsProof31 (n : ℕ) (hn : n < 31) : obsCheck n = true := by
  rcases lt_or_ge n 28 with h|h
  · exact obsProof28 n h
  have ht := inspect_spec (fun m => obsCheck (28+m)) blockBill28 (by omega : n-28 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
