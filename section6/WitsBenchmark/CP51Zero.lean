/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP51Shell_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 MovingPanels
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 11000000
set_option Elab.async false

theorem static_height (θ : ℝ) (i : Cell) : (state θ (refcut θ) i).q = 0 := by
  simp [state,shift,Lift.shift]

theorem static_cut (θ : ℝ) (i : Cell) : (state θ (refcut θ) i).vl = 0 := by
  simp [state]

theorem static_response (p : Parameters) (θ a : ℝ) (i : Cell) (x : ℝ) :
    V13.Flow.gfield (state θ (refcut θ)) (dens p) 0.04 a i x = 0 := by
  simp [V13.Flow.gfield,V13.Flow.gRow,V13.Flow.Hrow,static_cut,static_height]

theorem enclosure_diagonal (p : Parameters) (θ : ℝ) : Enclosure p θ (refcut θ) := by
  constructor
  · intro t _ a _
    simp [B,MovingPanels.form,vector,magnitude,diffcut,K,V13.Flow.gram,V13.Flow.pairing,
      V13.Flow.fieldQ,V13.Flow.atCut,static_cut,static_height]
  · intro a _
    simp [M,MovingPanels.form,vector,magnitude,diffcut,normG,V13.Flow.fieldNorm,
      V13.Flow.pairing,static_response]

theorem fixed_of_zero {θ : ℝ} {c : Cut → ℝ} (hc : Moved c (refcut θ))
    (h : ∀ i, diffcut c θ i = 0) : c = refcut θ := by
  have cases : ∀ j : Cut, displacement j = 0 ∨ ∃ k, free k = j := by decide +kernel
  funext j
  refine sub_eq_zero.mp ?_
  rcases cases j with hzero|⟨k,rfl⟩
  · refine abs_nonpos_iff.mp ((hc.2.2 j).trans ?_)
    rw [Rows.coord,hzero]
    norm_num
  · exact h k

theorem enclosure_of_nonzero {p : Parameters} {θ : ℝ} {c : Cut → ℝ}
    (hc : Moved c (refcut θ))
    (h : (∃ i, diffcut c θ i ≠ 0) → Enclosure p θ c) : Enclosure p θ c := by
  by_cases hv : ∃ i, diffcut c θ i ≠ 0
  · exact h hv
  push_neg at hv
  rw [fixed_of_zero hc hv]
  exact enclosure_diagonal p θ
end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end
