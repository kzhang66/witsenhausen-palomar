/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeo
public import WitsBenchmark.V14GeoRegionRegistry

@[expose] public section

/-! `regionTest` from the fast test -/
namespace BW.Geo
open Wits.Gaussian.V14.Geo BW
theorem region_of {a n : Nat} (h : all (fun x => force (Nat.add a x) fun k => bxT (iL k) (jL k) (iH k) (jH k) (regionCost k)) 0 n = true) : inspectAll (fun x => regionTest (a+x)) n = true :=
  inspect_of (fun x hx => by rw [force_eq] at hx; exact decide_eq_true (bxT_ok hx)) h
end BW.Geo
