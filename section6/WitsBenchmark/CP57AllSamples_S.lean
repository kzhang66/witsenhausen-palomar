/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpN0
public import WitsBenchmark.BpN1
public import WitsBenchmark.BpN2
public import WitsBenchmark.BpN3
public import WitsBenchmark.BpN4
public import WitsBenchmark.BpN5
public import WitsBenchmark.BpN6
public import WitsBenchmark.BpN7
public import WitsBenchmark.BpN8
public import WitsBenchmark.BpN9
public import WitsBenchmark.BpN10

@[expose] public section

/-! The eleven nominal phases; takes the place of CP57AllSamples. -/
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
set_option autoImplicit false
theorem nominal_verified : PureSamples := by
  apply pure_of_cases
  intro n
  fin_cases n
  · exact Bp.N0.verified
  · exact Bp.N1.verified
  · exact Bp.N2.verified
  · exact Bp.N3.verified
  · exact Bp.N4.verified
  · exact Bp.N5.verified
  · exact Bp.N6.verified
  · exact Bp.N7.verified
  · exact Bp.N8.verified
  · exact Bp.N9.verified
  · exact Bp.N10.verified
end Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
