/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpO0
public import WitsBenchmark.BpO1
public import WitsBenchmark.BpO2
public import WitsBenchmark.BpO3
public import WitsBenchmark.BpO4
public import WitsBenchmark.BpO5
public import WitsBenchmark.BpO6
public import WitsBenchmark.BpO7

@[expose] public section

/-! The eight outer samples. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
set_option Elab.async false
noncomputable section
namespace Bp.O
open Wits.Gaussian.V13.FixedPath.WideSample
open Wits.Gaussian.V14.Inward.Reach.Joint PanelEight
theorem check8 : Check8 := by
  intro j hj
  have h : ∀ n : Fin 8, |Wits.Gaussian.V13.FixedPath.truncForce (observation n)-Wide.yW (key n)| ≤ 2.8e-14 := by
    intro n
    fin_cases n
    · exact O0.sample
    · exact O1.sample
    · exact O2.sample
    · exact O3.sample
    · exact O4.sample
    · exact O5.sample
    · exact O6.sample
    · exact O7.sample
  exact h ⟨j.val,hj⟩
end Bp.O
