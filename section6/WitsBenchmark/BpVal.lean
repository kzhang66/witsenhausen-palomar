/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpPure

@[expose] public section

/-! The arc values of a nominal phase with literal abscissa and denominator. -/
set_option autoImplicit false
noncomputable section
namespace Bp.N
open Wits.Gaussian.V13.FixedPath (arcColumns atIndex)
open Wits.Gaussian.V14.Phase (ct)
open Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
def vl (a d : ℤ) (i : Fin 157) : ℤ := ((List.range 5).map fun k => atIndex (arcColumns i) k * ct a d k * d^(4-k)).sum
theorem vl_eq {n : Fin 11} {a d : ℤ} (h1 : nominal_ax7 n = a) (h2 : nominal_den7 = d) : vl a d = nominal_value7 n := by
  subst h1 h2
  rfl
end Bp.N
