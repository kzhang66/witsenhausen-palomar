/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndLevelBand

@[expose] public section

/-! ### V13EndLevelFrequency -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Discrete
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
open Complex (I)
open scoped Interval
variable {F : ℂ → ℂ} {A B D c w : ℝ}

def omega (M : ℝ) (n : ℤ) := 2*Real.pi*n*M
def dropRate := Real.exp (-(20*Real.pi))

theorem frequency_step (ha : 0 < A) (n : ℤ) :
    ∃ c : ℝ, |c| ≤ 1/A ∧ omega (10*A) n * c = (n.natAbs:ℝ)*(-(20*Real.pi)) := by
  have hp : 0 < 1/A := by positivity
  rw [Nat.cast_natAbs,Int.cast_abs]
  rcases le_total (0:ℝ) n with h|h
  · refine ⟨-(1/A),by rw [abs_neg,abs_of_pos hp],?_⟩
    rw [abs_of_nonneg h,omega]
    field_simp
    ring
  · refine ⟨1/A,by rw [abs_of_pos hp],?_⟩
    rw [abs_of_nonpos h,omega]
    field_simp
    ring

theorem frequency_bound (h : Band F A B D) (n : ℤ) :
    ‖∫ x : ℝ, tilt F (omega (10*A) n) x‖ ≤ B * dropRate ^ n.natAbs := by
  obtain ⟨c,hc,he⟩ := frequency_step (by linarith [h.large] : 0 < A) n
  have hs : omega (10*A) n * c ≤ 0 := by
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (by positivity))
  simpa only [he,Real.exp_nat_mul,dropRate] using damp h hc hs

theorem geometric_pair (B q : ℝ) (hq : 0 ≤ q) (ht : q < 1) :
    HasSum (fun n : ℤ => B*q^n.natAbs) (B*(1-q)⁻¹ + B*(1-q)⁻¹ - B) := by
  have hv := (hasSum_geometric_of_lt_one hq ht).mul_left B
  have hn : HasSum (fun n : ℕ => B*q^(n:ℤ).natAbs) (B*(1-q)⁻¹) := by simpa using hv
  have hm : HasSum (fun n : ℕ => B*q^(-(n:ℤ)).natAbs) (B*(1-q)⁻¹) := by simpa using hv
  simpa using HasSum.of_nat_of_neg (f:=fun n : ℤ => B*q^n.natAbs) hn hm

theorem paired_rate (B : ℝ) :
    HasSum (fun n : ℤ => B*dropRate^n.natAbs)
      (B + 2*B/(Real.exp (20*Real.pi)-1)) := by
  have hp : 1 < Real.exp (20*Real.pi) := Real.one_lt_exp_iff.mpr (by positivity)
  have hq : dropRate < 1 := Real.exp_lt_one_iff.mpr (by exact neg_neg_of_pos (by positivity))
  convert geometric_pair B _ (Real.exp_pos _).le hq using 1
  · rfl
  rw [Real.exp_neg]
  have he : 0 < Real.exp (20*Real.pi)-1 := by linarith
  have hs := Real.exp_pos (20*Real.pi)
  have h₁ : 0 < 1-(Real.exp (20*Real.pi))⁻¹ := by
    rw [←Real.exp_neg];exact sub_pos.mpr hq
  field_simp
  ring

end Wits.Gaussian.V13.Discrete
end
end

/-! ### V13EndLevelRescale -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Discrete
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
open Complex (I)
open scoped Interval
variable {F : ℂ → ℂ} {A B D c w : ℝ}

def scale (F : ℂ → ℂ) (M x : ℝ) := (M:ℂ)⁻¹ * F ((x/M:ℝ):ℂ)

theorem scale_int (h : Band F A B D) {M : ℝ} (hm : 0 < M) : Integrable (scale F M) := by
  have hi : Integrable (fun x : ℝ => F x) := by simpa using (h.bound 0 (base_line h)).1
  exact (hi.comp_div hm.ne').const_mul _

theorem scale_cont (h : Band F A B D) (M : ℝ) : Continuous (scale F M) :=
  continuous_const.mul ((band_cont h).comp (continuous_id.div_const M))

theorem scale_norm (h : Band F A B D) {M : ℝ} (hm : 0 < M) (x : ℝ) :
    ‖scale F M x‖ ≤ (M⁻¹*D) * Real.exp (-((x/M)^2/4)) := by
  rw [scale,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa using h.tail (x/M) 0 (base_line h)) (by positivity)

theorem translate_square {M L x : ℝ} (hm : 0 < M) (hx : |x| ≤ L) (n : ℤ) :
    -(((x+n)/M)^2/4) ≤ M^2+L+(n.natAbs:ℝ)*(-1) := by
  have ht : |(n:ℝ)| ≤ |x+n| + L := by
    simpa using (abs_sub (x+(n:ℝ)) x).trans (add_le_add_right hx _)
  have hz : |x+(n:ℝ)| ≤ ((x+n)/M)^2/4 + M^2 := by
    rw [←sub_le_iff_le_add,le_div_iff₀ (by norm_num : (0:ℝ)<4),div_pow,le_div_iff₀ (by positivity : 0 < M^2)]
    nlinarith [sq_nonneg (|x+(n:ℝ)|-2*M^2),sq_abs (x+(n:ℝ))]
  rw [Nat.cast_natAbs,Int.cast_abs]
  linarith

end Wits.Gaussian.V13.Discrete
end
end

/-! ### V13EndLevelUnfold -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Discrete
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
open Complex (I)
open scoped Interval
variable {F : ℂ → ℂ} {A B D c w : ℝ}

theorem unfold_line {g : ℝ → ℂ} (hi : Integrable g) :
    (∫ x : ℝ in (0:ℝ)..1, ∑' n : ℤ, g (x+n)) = ∫ x : ℝ, g x := by
  have hn := hi.norm.hasSum_intervalIntegral_comp_add_int
  have hg := hi.hasSum_intervalIntegral_comp_add_int
  simp only [intervalIntegral.integral_of_le zero_le_one] at hn hg ⊢
  exact HasSum.unique (hasSum_integral_of_summable_integral_norm
    (F:=fun n : ℤ => fun x : ℝ => g (x+n))
    (fun n => (hi.comp_add_right (n:ℝ)).integrableOn) hn.summable) hg

def harmonic (n : ℤ) (x : ℝ) := fourier (-n) (x:UnitAddCircle)

theorem harm_norm (n : ℤ) (x : ℝ) : ‖harmonic n x‖ = 1 :=
  (AddCircle.toCircle (-n • x)).norm_coe

theorem harm_add (n j : ℤ) (x : ℝ) : harmonic n (x+j) = harmonic n x := by
  have hh : Function.Periodic (harmonic n) 1 :=
    Function.Periodic.comp (fun x => AddCircle.coe_add_period 1 x) (fourier (-n))
  simpa only [mul_one] using hh.int_mul j x

theorem times_harmonic {g : ℝ → ℂ} (hi : Integrable g) (n : ℤ) :
    Integrable (fun x => harmonic n x * g x) := by
  have hc : Continuous (harmonic n) := (fourier (-n)).continuous.comp continuous_quotient_mk'
  exact hi.norm.mono' (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (.of_forall fun x => by simp only [norm_mul,harm_norm,one_mul,le_refl])

theorem integrate_grid {g : ℝ → ℂ} (hi : Integrable g) (n : ℤ) :
    (∫ x : ℝ in (0:ℝ)..1, harmonic n x * (∑' j : ℤ, g (x+j))) =
    ∫ x : ℝ, harmonic n x * g x := by
  rw [←unfold_line (times_harmonic hi n)]
  simp_rw [harm_add,tsum_mul_left]

end Wits.Gaussian.V13.Discrete
end
end
