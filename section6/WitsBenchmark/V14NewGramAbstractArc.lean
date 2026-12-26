/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseMoved

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion
set_option maxRecDepth 22000
set_option maxHeartbeats 14000000
set_option Elab.async false
open V13.FixedPath

/- The angle modes and polynomial approximants come from V14PhaseEllipse.
   Here the Fourier calculation is specialized to radius 28/5, as used in
   the moving-cut section. -/
def circle56 (t : ℝ) := (28/5:ℂ) * mode 1 t

theorem circle_norm (t : ℝ) : ‖circle56 t‖ = 28/5 := by
  rw [circle56,norm_mul,mode_norm,norm_div]
  norm_num

theorem circle_pos (t : ℝ) : circle56 t ≠ 0 :=
  norm_pos_iff.mp (by rw [circle_norm];norm_num)

theorem circle_pow (n : ℕ) (t : ℝ) :
    circle56 t ^ n = (28/5:ℂ)^n * mode n t ∧
    (circle56 t)⁻¹ ^ n = ((28/5:ℂ)^n)⁻¹ * mode (-n) t := by
  have he : (mode 1 t)^n = mode n t := by
    rw [mode,mode,←Complex.exp_nat_mul,Int.cast_one,Int.cast_natCast]
    ring_nf
  have hn : (mode n t)⁻¹ = mode (-n) t := by
    rw [mode,mode,←Complex.exp_neg,Int.cast_neg,neg_mul,neg_mul]
  rw [inv_pow,circle56,mul_pow,he,mul_inv,hn]
  exact ⟨rfl,rfl⟩

def response (a : ℂ) (j k : ℕ) (t : ℝ) :=
  a*T j (jouk (circle56 t))*mode (-k) t

theorem resolve (a : ℂ) (j k : ℕ) (t : ℝ) :
    response a j k t =
      a*((28/5:ℂ)^j/2)*mode (j + -(k:ℤ)) t +
      a*(((28/5:ℂ)^j)⁻¹/2)*mode (-(j:ℤ) + -(k:ℤ)) t := by
  rw [response,liftT j (circle_pos t),(circle_pow j t).1,(circle_pow j t).2,
    ←mode_add,←mode_add]
  ring

theorem response_cont (a : ℂ) (j k : ℕ) : Continuous (response a j k) := by
  simp_rw [show response a j k = _ from funext (resolve a j k)]
  exact (continuous_const.mul (mode_cont _)).add (continuous_const.mul (mode_cont _))

def alpha (k : ℕ) : ℝ := if k = 0 then 1 else (28/5)^k/2

theorem response_integral (a : ℂ) (j k : ℕ) :
    (∫ t in (0:ℝ)..2*Real.pi, response a j k t) =
    if j=k then a * alpha k * ((2*Real.pi:ℝ):ℂ) else 0 := by
  simp_rw [resolve]
  erw [intervalIntegral.integral_add
    ((continuous_const.mul (mode_cont _)).intervalIntegrable _ _)
    ((continuous_const.mul (mode_cont _)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    mode_integral,mode_integral]
  by_cases h : j = k
  · subst j
    by_cases hk : k=0
    · subst k
      simp [alpha]
      ring
    have he : -(k:ℤ) + -(k:ℤ) ≠ 0 := by omega
    simp [alpha,hk,he]
  have h₁ : (j:ℤ) + -(k:ℤ) ≠ 0 := by omega
  have h₂ : -(j:ℤ) + -(k:ℤ) ≠ 0 := by omega
  simp [h,h₁,h₂]

variable {P : ℂ → ℂ} {a : ℕ → ℂ} {N k : ℕ} {B : ℝ}

theorem coeff_integral (hp : ∀ z, P z = ∑ j ∈ Finset.range N, a j*T j z)
    (hk : k < N) :
    (∫ t in (0:ℝ)..2*Real.pi, P (jouk (circle56 t))*mode (-k) t) =
    a k * alpha k * ((2*Real.pi:ℝ):ℂ) := by
  simp only [hp,Finset.sum_mul]
  change (∫ t in (0:ℝ)..2*Real.pi, ∑ j ∈ Finset.range N, response (a j) j k t) = _
  rw [intervalIntegral.integral_finsetSum
    (fun j _ => (response_cont (a j) j k).intervalIntegrable _ _)]
  simp [response_integral,hk]

theorem coefficient (hp : ∀ z, P z = ∑ j ∈ Finset.range N, a j*T j z)
    (hb : ∀ t, ‖P (jouk (circle56 t))‖ ≤ B)
    (hk : k < N) : ‖a k‖ ≤ 2*B*((28/5:ℝ)⁻¹)^k := by
  have hh : ‖a k * alpha k * ((2*Real.pi:ℝ):ℂ)‖ ≤ B*|(2*Real.pi:ℝ)-0| := by
    rw [←coeff_integral hp hk]
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro t _
    rw [norm_mul,mode_norm,mul_one]
    exact hb t
  have ha : (28/5)^k/2 ≤ alpha k := by
    rw [alpha];split
    next h => rw [h];norm_num
    exact le_rfl
  have h0 : 0 < alpha k := lt_of_lt_of_le (by positivity) ha
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,sub_zero,abs_of_pos Real.two_pi_pos,abs_of_pos h0] at hh
  have he := le_of_mul_le_mul_right hh Real.two_pi_pos
  rw [inv_pow,←div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < (28/5:ℝ)^k)]
  linarith only [he,mul_le_mul_of_nonneg_left ha (norm_nonneg (a k))]

theorem circle_radius (t : ℝ) : ‖jouk (circle56 t)‖ ≤ 3.1 := by
  rw [jouk,norm_div]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_inv,circle_norm]
  norm_num

variable {F : ℂ → ℂ}

theorem finite_approx (hf : DifferentiableOn ℂ F (Metric.closedBall 0 3.5))
    (hb : ∀ t, ‖F (jouk (circle56 t))‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) (M : ℕ) :
    ∃ (N : ℕ) (a : ℕ → ℂ),
      (∀ k < M+N, ‖a k‖ ≤ 2*(B+δ)*((28/5:ℝ)⁻¹)^k) ∧
      (∀ z : ℂ, ‖z‖ ≤ 3.1 → ‖F z - ∑ k ∈ Finset.range (M+N), a k*T k z‖ < δ) := by
  obtain ⟨P,hP,hE⟩ := approximate hf hδ
  obtain ⟨N,a,ha⟩ := longer hP
  have he := ha (M+N) (by omega)
  have hh (t : ℝ) : ‖P (jouk (circle56 t))‖ ≤ B+δ := by
    refine (norm_le_norm_add_norm_sub (F (jouk (circle56 t))) _).trans ?_
    exact add_le_add (hb t) (hE _ (circle_radius t)).le
  exact ⟨N,a,fun _ hk => coefficient he hh hk,fun z hz => by rw [←he];exact hE z hz⟩

theorem terms_bound {x : ℝ} {a : ℕ → ℂ} (N : ℕ) (hx : |x| ≤ 1) (hB : 0 ≤ B)
    (ha : ∀ k < N, ‖a k‖ ≤ B*((28/5:ℝ)⁻¹)^k) (M : ℕ) :
    ‖∑ k ∈ Finset.range N, a k*T (M+k) x‖ ≤ B*(28/23) := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((geometric_sum (by norm_num : 0 ≤ (28/5:ℝ)⁻¹) (by norm_num) N).trans (by norm_num)) hB)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (real_bound hx _)).trans
    (ha k (Finset.mem_range.mp hk))


end Wits.Gaussian.V14.Phase.Ellipse.Motion
