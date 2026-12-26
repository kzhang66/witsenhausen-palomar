/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoObsBlock16

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem blockBill19 : inspectAll (fun n => obsCheck (19+n)) 3 = true := BW.Geo.obs_of (by decide +kernel)

theorem obsProof22 (n : ℕ) (hn : n < 22) : obsCheck n = true := by
  rcases lt_or_ge n 19 with h|h
  · exact obsProof19 n h
  have ht := inspect_spec (fun m => obsCheck (19+m)) blockBill19 (by omega : n-19 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
