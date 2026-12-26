/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoObsBlock55

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem blockBill58 : inspectAll (fun n => obsCheck (58+n)) 3 = true := BW.Geo.obs_of (by decide +kernel)

theorem obsProof61 (n : ℕ) (hn : n < 61) : obsCheck n = true := by
  rcases lt_or_ge n 58 with h|h
  · exact obsProof58 n h
  have ht := inspect_spec (fun m => obsCheck (58+m)) blockBill58 (by omega : n-58 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
