/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseCoeff

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

namespace Ellipse

variable {F : ℂ → ℂ} {B x r : ℝ}

theorem geometric_sum (hr : 0 ≤ r) (hr' : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r^k ≤ (1-r)⁻¹ := by
  have h := hasSum_geometric_of_lt_one hr hr'
  exact (h.summable.sum_le_tsum (Finset.range N) (fun _ _ => by positivity)).trans_eq h.tsum_eq

theorem real_bound (hx : |x| ≤ 1) (n : ℕ) : ‖T n x‖ ≤ 1 := by
  rw [realT,Complex.norm_real,Real.norm_eq_abs]
  exact cheb_bounded n hx

theorem terms_bound {a : ℕ → ℂ} (N : ℕ) (hx : |x| ≤ 1) (hB : 0 ≤ B)
    (ha : ∀ k < N, ‖a k‖ ≤ B*((6:ℝ)⁻¹)^k) (M : ℕ) :
    ‖∑ k ∈ Finset.range N, a k*T (M+k) x‖ ≤ B*(6/5) := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((geometric_sum (by norm_num : 0 ≤ (6:ℝ)⁻¹) (by norm_num) N).trans (by norm_num)) hB)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (real_bound hx _)).trans
    (ha k (Finset.mem_range.mp hk))

def approx (F : ℂ → ℂ) (N : ℕ) (z : ℂ) := ∑ k ∈ Finset.range N, coef F k * T k z

theorem ellipse_tail (hf : DifferentiableOn ℂ F (Metric.closedBall 0 3.5))
    (hb : ∀ t, ‖F (jouk (circle6 t))‖ ≤ B) (hB : 0 < B)
    (hx : |x| ≤ 1) (M : ℕ) :
    ‖F x - approx F M x‖ ≤ 9*B*((6:ℝ)⁻¹)^M := by
  let δ := B*((6:ℝ)⁻¹)^M
  have hd : 0 < δ := by unfold δ;positivity
  have hu : δ ≤ B := mul_le_of_le_one_right hB.le
    (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨P,hp,he⟩ := approximate hf hd
  obtain ⟨N,a,ha⟩ := longer hp
  have hP := ha (M+N) (by omega)
  have hp' (t) : ‖P (jouk (circle6 t))‖ ≤ B+δ :=
    (norm_le_norm_add_norm_sub (F (jouk (circle6 t))) _).trans
      (add_le_add (hb t) (he _ (circle_radius t)).le)
  let Q := ∑ k ∈ Finset.range M, a k*T k x
  have h₁ : ‖P x-Q‖ ≤ 4*δ*(6/5) := by
    unfold Q
    rw [hP,Finset.sum_range_add,add_sub_cancel_left]
    refine terms_bound (a:=fun k => a (M+k)) N hx (by positivity) ?_ M
    intro k hk
    refine (coefficient hP hp' (show M+k < M+N by omega)).trans ?_
    rw [pow_add,←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [show 4*δ = 4*B*((6:ℝ)⁻¹)^M by unfold δ;ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [hu]) (by positivity)
  have h₂ : ‖approx F M x-Q‖ ≤ 2*δ*(6/5) := by
    have hh := terms_bound (a:=fun k => coef F k-a k) M hx
      (show 0 ≤ 2*δ by positivity) (fun _ hk => coef_close hf hP he (by omega)) 0
    simpa only [zero_add,sub_mul,Finset.sum_sub_distrib,approx,Q] using hh
  have hx' : ‖(x:ℂ)‖ ≤ 3.1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hx.trans (by norm_num)
  rw [norm_sub_rev] at h₂
  have ht (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖+‖y-z‖ := by
    simpa only [dist_eq_norm] using dist_triangle x y z
  refine (ht _ (P x) _).trans ?_
  have hr := ht (P x) Q (approx F M x)
  change _ ≤ 9*B*((6:ℝ)⁻¹)^M
  have hd' : δ = B*((6:ℝ)⁻¹)^M := rfl
  linarith only [hr,he _ hx',h₁,h₂,hd',hd]

end Ellipse

end Wits.Gaussian.V14.Phase
