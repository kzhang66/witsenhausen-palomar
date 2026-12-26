/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoObsBlock37

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem blockBill40 : inspectAll (fun n => obsCheck (40+n)) 3 = true := BW.Geo.obs_of (by decide +kernel)

theorem obsProof43 (n : ℕ) (hn : n < 43) : obsCheck n = true := by
  rcases lt_or_ge n 40 with h|h
  · exact obsProof40 n h
  have ht := inspect_spec (fun m => obsCheck (40+m)) blockBill40 (by omega : n-40 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
