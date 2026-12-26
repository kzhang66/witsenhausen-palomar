/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoObsBlock22

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem blockBill25 : inspectAll (fun n => obsCheck (25+n)) 3 = true := BW.Geo.obs_of (by decide +kernel)

theorem obsProof28 (n : ℕ) (hn : n < 28) : obsCheck n = true := by
  rcases lt_or_ge n 25 with h|h
  · exact obsProof25 n h
  have ht := inspect_spec (fun m => obsCheck (25+m)) blockBill25 (by omega : n-25 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
