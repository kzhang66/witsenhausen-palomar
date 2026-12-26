/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoObsBlock70

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem blockBill73 : inspectAll (fun n => obsCheck (73+n)) 1 = true := BW.Geo.obs_of (by decide +kernel)

theorem obsProof74 (n : ℕ) (hn : n < 74) : obsCheck n = true := by
  rcases lt_or_ge n 73 with h|h
  · exact obsProof73 n h
  have ht := inspect_spec (fun m => obsCheck (73+m)) blockBill73 (by omega : n-73 < 1)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
