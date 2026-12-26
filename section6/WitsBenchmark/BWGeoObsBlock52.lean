/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoObsBlock49

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem blockBill52 : inspectAll (fun n => obsCheck (52+n)) 3 = true := BW.Geo.obs_of (by decide +kernel)

theorem obsProof55 (n : ℕ) (hn : n < 55) : obsCheck n = true := by
  rcases lt_or_ge n 52 with h|h
  · exact obsProof52 n h
  have ht := inspect_spec (fun m => obsCheck (52+m)) blockBill52 (by omega : n-52 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
