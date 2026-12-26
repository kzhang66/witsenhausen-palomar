/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoObsBlock46

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem blockBill49 : inspectAll (fun n => obsCheck (49+n)) 3 = true := BW.Geo.obs_of (by decide +kernel)

theorem obsProof52 (n : ℕ) (hn : n < 52) : obsCheck n = true := by
  rcases lt_or_ge n 49 with h|h
  · exact obsProof49 n h
  have ht := inspect_spec (fun m => obsCheck (49+m)) blockBill49 (by omega : n-49 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
