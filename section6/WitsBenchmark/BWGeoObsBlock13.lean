/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoObsBlock10

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem blockBill13 : inspectAll (fun n => obsCheck (13+n)) 3 = true := BW.Geo.obs_of (by decide +kernel)

theorem obsProof16 (n : ℕ) (hn : n < 16) : obsCheck n = true := by
  rcases lt_or_ge n 13 with h|h
  · exact obsProof13 n h
  have ht := inspect_spec (fun m => obsCheck (13+m)) blockBill13 (by omega : n-13 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
