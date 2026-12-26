/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeo
public import WitsBenchmark.V14GeoObsRegistry

@[expose] public section

/-! `obsCheck` from the fast test -/
namespace BW.Geo
open Wits.Gaussian.V14.Geo BW
theorem obs_of {a n : Nat} (h : all (fun x => force (Nat.add a x) fun k => obT (Nat.add 40 k) 167 (obsWord k)) 0 n = true) : inspectAll (fun x => obsCheck (a+x)) n = true :=
  inspect_of (fun x hx => by rw [force_eq] at hx; exact decide_eq_true (obT_ok hx)) h
end BW.Geo
