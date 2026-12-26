/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseEdge

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ y c : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

theorem weighted_edge_bound {a p q u h t : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a) (h₁ : a ≤ 500*p) (h₂ : a ≤ 500*q)
    (hu : |u| ≤ 45) (ht : |t| ≤ 45) (hh : |t-h| < 1/10^31)
    (hd : |q-p| < p/10^34) :
    |a*(u-t)/q-a*(u-h)/p| < 1/10^27 := by
  have h₃ : |a/p| ≤ 500 := by
    rw [abs_of_nonneg (div_nonneg ha hp.le),div_le_iff₀ hp]
    exact h₁
  have h₄ : |a*(u-t)/q| ≤ 45000 := by
    rw [abs_div,abs_mul,abs_of_pos hq,abs_of_nonneg ha,div_le_iff₀ hq]
    have hm := mul_le_mul h₂ ((abs_sub _ _).trans (add_le_add hu ht))
      (abs_nonneg _) (by positivity)
    linarith only [hm]
  have h₅ : |(q-p)/p| ≤ 1/10^34 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [hd]
  have he : a*(u-t)/q-a*(u-h)/p =
      a/p*(h-t)-(a*(u-t)/q)*((q-p)/p) := by field_simp;ring
  rw [he]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul,abs_mul,abs_sub_comm h t]
  exact (add_le_add (mul_le_mul h₃ hh.le (abs_nonneg _) (by norm_num))
    (mul_le_mul h₄ h₅ (abs_nonneg _) (by norm_num))).trans_lt (by norm_num)

def exactEdge (θ : ℝ) (v : Fin 14 → ℝ) (y c : ℝ) (i : Fin 13) :=
  sourcePdf c*V13.Flow.E (fitted θ v y) y (raised θ v i c)/density θ v y
def meshEdge (θ : ℝ) (v : Fin 14 → ℝ) (y c : ℝ) (i : Fin 13) :=
  sourcePdf c*V13.Flow.E (meshFitted θ v y) y (raised θ v i c)/
    rDensity (moveM θ v) (moveU θ v) y

theorem edge_error (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (he : edgeOf θ v i c) (hy : |y| ≤ 57) :
    |meshEdge θ v y c i - exactEdge θ v y c i| < 1/10^27 := by
  obtain ⟨h₁,h₂⟩ := edge_mesh ht hv he hy
  have hp := (Real.exp_pos _).trans (continuous_floor ht hv hy)
  have hq := real_weight_pos (moved_strip ht hv) y
  have hu := (displaced_geometry ht hv (edge_node ht hv he).1).2.1
  have hh := weighted_edge_bound hp hq (mul_pos (sourcePdf_pos c) (gauss_pos _)).le
    h₁ h₂ (hu.le.trans (by norm_num)) (mesh_bound ht hv y) (posterior_error ht hv hy)
    (mass_error ht hv hy)
  unfold meshEdge exactEdge V13.Flow.E
  rw [mul_comm (_ - meshFitted _ _ _) (gauss _),mul_comm (_ - fitted _ _ _) (gauss _),
    ←mul_assoc,←mul_assoc]
  exact hh

end Ellipse

end Wits.Gaussian.V14.Phase
