/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E18Holo
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Claim E.18. The posterior weights at a complex phase stay in a fixed sector,
up to weights which are far below the retained mass. The denominator is therefore
bounded below by a fixed part of the total variation. -/
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- Weights in one sector, and a smaller exceptional part. -/
theorem sector_lower {n : ℕ} {W : Fin n → ℝ → ℂ} {s κ m : ℝ}
    (hc : ∀ i, ContinuousOn (W i) (Icc (-1) 1)) (hs : 0 ≤ s) (hm : 0 ≤ m)
    (hr : ∀ i, ∀ z ∈ Icc (-1:ℝ) 1, s*‖W i z‖-κ ≤ (W i z).re)
    (hi : ∃ i, ∀ z ∈ Icc (-1:ℝ) 1, m ≤ ‖W i z‖) (hκ : 2*n*κ ≤ s*m) :
    s/2*(∑ i, ∫ z in (-1:ℝ)..1, ‖W i z‖) ≤ ‖∑ i, ∫ z in (-1:ℝ)..1, W i z‖ ∧
      2*m ≤ ∑ i, ∫ z in (-1:ℝ)..1, ‖W i z‖ := by
  have hu : uIcc (-1:ℝ) 1 = Icc (-1) 1 := uIcc_of_le (by norm_num)
  have hI (i) : IntervalIntegrable (W i) volume (-1) 1 :=
    (hu.symm ▸ hc i : ContinuousOn (W i) (uIcc (-1) 1)).intervalIntegrable
  have hN (i) : IntervalIntegrable (fun z => ‖W i z‖) volume (-1) 1 := (hI i).norm
  have hR (i) : IntervalIntegrable (fun z => (W i z).re) volume (-1) 1 :=
    (hu.symm ▸ Complex.continuous_re.comp_continuousOn (hc i) :
      ContinuousOn (fun z => (W i z).re) (uIcc (-1) 1)).intervalIntegrable
  have h₁ (i) : s*(∫ z in (-1:ℝ)..1, ‖W i z‖)-2*κ ≤ ∫ z in (-1:ℝ)..1, (W i z).re := by
    have h := intervalIntegral.integral_mono_on (by norm_num)
      (((hN i).const_mul s).sub intervalIntegrable_const) (hR i) (hr i)
    rw [intervalIntegral.integral_sub ((hN i).const_mul s) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at h
    norm_num at h ⊢
    linarith only [h]
  have h₂ (i) : (∫ z in (-1:ℝ)..1, W i z).re = ∫ z in (-1:ℝ)..1, (W i z).re :=
    (Complex.reCLM.intervalIntegral_comp_comm (hI i)).symm
  have h₃ (i) : 0 ≤ ∫ z in (-1:ℝ)..1, ‖W i z‖ :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => norm_nonneg _
  have h₄ : 2*m ≤ ∑ i, ∫ z in (-1:ℝ)..1, ‖W i z‖ := by
    obtain ⟨i,h⟩ := hi
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => h₃ i) (Finset.mem_univ i))
    have h := intervalIntegral.integral_mono_on (by norm_num)
      (intervalIntegrable_const (c := m)) (hN i) h
    rw [intervalIntegral.integral_const] at h
    norm_num at h
    linarith only [h]
  refine ⟨?_,h₄⟩
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.re_sum,Finset.sum_congr rfl fun i _ => h₂ i]
  have h₅ := Finset.sum_le_sum (s := Finset.univ) fun i _ => h₁ i
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h₅
  nlinarith only [h₅,hκ,h₄,hs]

theorem mean_upper {n : ℕ} {W R : Fin n → ℝ → ℂ} {ρ : ℝ}
    (hc : ∀ i, ContinuousOn (W i) (Icc (-1) 1))
    (hR : ∀ i, ∀ z ∈ Icc (-1:ℝ) 1, ‖R i z‖ ≤ ρ) :
    ‖∑ i, ∫ z in (-1:ℝ)..1, W i z*R i z‖ ≤ ρ*∑ i, ∫ z in (-1:ℝ)..1, ‖W i z‖ := by
  have hu : uIcc (-1:ℝ) 1 = Icc (-1) 1 := uIcc_of_le (by norm_num)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hI : IntervalIntegrable (W i) volume (-1) 1 :=
    (hu.symm ▸ hc i : ContinuousOn (W i) (uIcc (-1) 1)).intervalIntegrable
  rw [←intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_of_le (by norm_num),intervalIntegral.integral_of_le (by norm_num)]
  refine norm_integral_le_of_norm_le ((intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by norm_num)).mp (hI.norm.const_mul ρ)) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun z hz => ?_)
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hR i z (Ioc_subset_Icc_self hz)) (norm_nonneg _)

theorem cells_bound {n : ℕ} {W : Fin n → ℝ → ℂ} {C : ℝ}
    (h : ∀ i, ∀ z ∈ Icc (-1:ℝ) 1, ‖W i z‖ ≤ C) :
    ‖∑ i, ∫ z in (-1:ℝ)..1, W i z‖ ≤ n*(2*C) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq
    (b := ∑ _i : Fin n, 2*C) (by simp))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := W i) (C := C)
    (a := -1) (b := 1) fun z hz => h i z (by
      rw [uIoc_of_le (by norm_num)] at hz
      exact Ioc_subset_Icc_self hz)
  norm_num at h
  linarith only [h]

theorem cut_bound {n : ℕ} {W : Fin n → ℂ} {C : ℝ} (h : ∀ i, ‖W i‖ ≤ C) :
    ‖∑ i, W i‖ ≤ n*C :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans_eq (by simp))

/-- One weight with phase at most 0.83. -/
theorem sector_point {L E : ℂ} (hL : 3.4 ≤ L.re) (hi : |L.im| ≤ 0.1) (ha : |E.im| ≤ 0.83) :
    0.6*‖L*Complex.exp E‖ ≤ (L*Complex.exp E).re := by
  have hc : 0.6555 ≤ Real.cos E.im := by
    have h := Real.one_sub_sq_div_two_le_cos (x := E.im)
    have h' : E.im^2 ≤ 0.83^2 := sq_le_sq.mpr (by
      rw [abs_of_pos (by norm_num : (0:ℝ) < 0.83)]; exact ha)
    norm_num at h'
    linarith only [h,h']
  have hn : ‖L‖ ≤ L.re+0.1 := by
    refine (Complex.norm_le_abs_re_add_abs_im L).trans ?_
    rw [abs_of_nonneg (by linarith only [hL])]
    linarith only [hi]
  have hs : L.im*Real.sin E.im ≤ 0.1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul hi (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hp := Real.exp_pos E.re
  rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.exp_re,Complex.exp_im]
  have h₁ : L.re*0.6555 ≤ L.re*Real.cos E.im :=
    mul_le_mul_of_nonneg_left hc (by linarith only [hL])
  have h₂ : 0.6*‖L‖ ≤ L.re*Real.cos E.im-L.im*Real.sin E.im := by linarith only [h₁,hn,hs,hL]
  calc 0.6*(‖L‖*Real.exp E.re) = (0.6*‖L‖)*Real.exp E.re := by ring
    _ ≤ (L.re*Real.cos E.im-L.im*Real.sin E.im)*Real.exp E.re :=
      mul_le_mul_of_nonneg_right h₂ hp.le
    _ = _ := by ring

/-- Exponent of one source and observation weight. -/
def expo (X r : ℂ) (y : ℝ) : ℂ := -(X^2/50)+-(((y:ℂ)-r)^2/2)

theorem expo_re (X r : ℂ) (y : ℝ) :
    (expo X r y).re = -((X.re^2-X.im^2)/50)-((y-r.re)^2-r.im^2)/2 := by
  unfold expo
  rw [show (50:ℂ) = ((50:ℝ):ℂ) by norm_num,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,Complex.add_re,
    Complex.neg_re,Complex.neg_re,Complex.div_ofReal_re,Complex.div_ofReal_re,pow_two,pow_two,
    Complex.mul_re,Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem expo_im (X r : ℂ) (y : ℝ) :
    (expo X r y).im = -(X.re*X.im/25)+(y-r.re)*r.im := by
  unfold expo
  rw [show (50:ℂ) = ((50:ℝ):ℂ) by norm_num,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,Complex.add_im,
    Complex.neg_im,Complex.neg_im,Complex.div_ofReal_im,Complex.div_ofReal_im,pow_two,pow_two,
    Complex.mul_im,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem expo_angle {X r : ℂ} {y : ℝ} (hX : |X.re| ≤ 50) (hX' : |X.im| ≤ 0.1)
    (hr : |y-r.re| * |r.im| ≤ 0.63) : |(expo X r y).im| ≤ 0.83 := by
  rw [expo_im]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 25)]
  have h := mul_le_mul hX hX' (abs_nonneg _) (by norm_num)
  linarith only [h,hr]

theorem expo_upper {X r : ℂ} {y : ℝ} (hX : |X.im| ≤ 0.1) (hr : |r.im| ≤ 0.03) :
    (expo X r y).re ≤ 0.001-(y-r.re)^2/2 := by
  rw [expo_re]
  have h₁ : X.im^2 ≤ 0.1^2 := sq_le_sq.mpr (by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 0.1)]; exact hX)
  have h₂ : r.im^2 ≤ 0.03^2 := sq_le_sq.mpr (by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 0.03)]; exact hr)
  nlinarith only [h₁,h₂,sq_nonneg X.re]

theorem expo_lower {X r : ℂ} {y d : ℝ} (hX : |X.re| ≤ 50) (hr : |y-r.re| ≤ d) :
    -50-d^2/2 ≤ (expo X r y).re := by
  rw [expo_re]
  have h₁ : X.re^2 ≤ 50^2 := sq_le_sq.mpr (by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 50)]; exact hX)
  have h₂ : (y-r.re)^2 ≤ d^2 := sq_le_sq.mpr (hr.trans (le_abs_self d))
  nlinarith only [h₁,h₂,sq_nonneg X.im,sq_nonneg r.im]

/-- The exceptional weights are negligible against one retained cell. -/
theorem gap_exp : 1000*Real.exp (0.001-21^2/2) ≤ Real.exp (-50-17^2/2) := by
  have h : 1000 ≤ Real.exp 25 := by
    have h := Real.add_one_le_exp (1:ℝ)
    have h' : (2:ℝ)^25 ≤ Real.exp 1^25 := pow_le_pow_left₀ (by norm_num) (by linarith) _
    rw [←Real.exp_nat_mul] at h'
    norm_num at h'
    linarith only [h']
  calc _ ≤ Real.exp 25*Real.exp (0.001-21^2/2) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ ≤ _ := by rw [←Real.exp_add]; exact Real.exp_le_exp.mpr (by norm_num)

end Wits.Gaussian.V14.Interpolation.Extension
