/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoObsBlock43

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem blockBill46 : inspectAll (fun n => obsCheck (46+n)) 3 = true := BW.Geo.obs_of (by decide +kernel)

theorem obsProof49 (n : ℕ) (hn : n < 49) : obsCheck n = true := by
  rcases lt_or_ge n 46 with h|h
  · exact obsProof46 n h
  have ht := inspect_spec (fun m => obsCheck (46+m)) blockBill46 (by omega : n-46 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
