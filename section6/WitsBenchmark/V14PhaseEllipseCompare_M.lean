/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndFlowCells
public import WitsBenchmark.V14PhaseEllipseSlice

@[expose] public section

/-! ### V14PhaseEllipseCompare -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {a b c x y u : ℝ} {Z U : ℂ}

def sourceInflation : ℝ := 50*9.5/25+13.3^2/50
def likelihoodInflation : ℝ := (1.81+0.20)*29+(0.20^2+1.81^2)/2

def sourceEnvelope (Z : ℂ) := unitFactor/5 * Real.exp (-((Z.re^2-Z.im^2)/50))
def kernelEnvelope (y : ℝ) (U : ℂ) := gauss (y-U.re) * Real.exp (U.im^2/2)

theorem source_compare (hc : |c| ≤ 50) (hx : |c| ≤ |Z.re|+9.5) (hy : |Z.im| ≤ 13.3) :
    sourceEnvelope Z ≤ Real.exp sourceInflation * sourcePdf c := by
  have hd : c^2-Z.re^2 ≤ 2*50*9.5 := by
    rcases le_or_gt |c| |Z.re| with h|h
    · linarith only [sq_le_sq.mpr h]
    have hh := mul_le_mul (show |c|-|Z.re| ≤ 9.5 by linarith only [hx])
      (show |c|+|Z.re| ≤ 100 by linarith only [hc,h]) (by positivity) (by norm_num)
    rw [sub_mul, mul_add, mul_add] at hh
    nlinarith only [hh,sq_abs c,sq_abs Z.re]
  have hh : Z.im^2 ≤ 13.3^2 := by
    exact sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0:ℝ) < 13.3)];exact hy)
  rw [sourceEnvelope,sourcePdf,sourceShape,mul_left_comm (Real.exp _),← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (div_nonneg norm_pos.le (by norm_num))
  unfold sourceInflation
  linarith only [hd,hh]

theorem signal_compare (ha : |y-a| ≤ 29) (hu : |u-a| ≤ 0.20) (hz : ‖U-(a:ℂ)‖ ≤ 1.81) :
    kernelEnvelope y U ≤ Real.exp likelihoodInflation * gauss (y-u) := by
  have hr : |U.re-a| ≤ 1.81 := by
    simpa only [Complex.sub_re,Complex.ofReal_re] using
      (Complex.abs_re_le_norm _).trans hz
  have hi : |U.im| ≤ 1.81 := by
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using
      (Complex.abs_im_le_norm _).trans hz
  have hm : (U.re-u)*(y-a) ≤ (1.81+0.20)*29 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul ((abs_sub_le U.re a u).trans
      (add_le_add hr (by rwa [abs_sub_comm]))) ha (abs_nonneg _) (by norm_num)
  have h₁ : U.im^2 ≤ 1.81^2 := sq_le_sq.mpr
    (by rw [abs_of_pos (by norm_num : (0:ℝ)<1.81)];exact hi)
  have h₂ : (u-a)^2 ≤ 0.20^2 := sq_le_sq.mpr
    (by rw [abs_of_pos (by norm_num : (0:ℝ)<0.20)];exact hu)
  rw [kernelEnvelope,gauss,gauss,mul_assoc,mul_left_comm (Real.exp likelihoodInflation),
    ←Real.exp_add,←Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) norm_pos.le
  unfold likelihoodInflation
  linarith only [hm,h₁,h₂,sq_nonneg (U.re-a)]

theorem combined_inflation :
    4.53 * Real.exp sourceInflation * Real.exp likelihoodInflation <
      0.04 * Real.exp 88 := by
  have he : 4.53 < 0.04*Real.exp 5 := by
    have hh : (2.7:ℝ)^5 ≤ Real.exp 5 := by
      rw [show (5:ℝ) = (5:ℕ)*1 by norm_num,Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 5
    linarith only [hh]
  rw [mul_assoc,←Real.exp_add]
  refine (mul_lt_mul_of_pos_right he (Real.exp_pos _)).trans_le ?_
  rw [mul_assoc,←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by norm_num [sourceInflation,likelihoodInflation])) (by norm_num)

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/-! ### V14PhaseEllipseEndpoint -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

def damp (y : ℝ) := Real.exp (0.002*(|y|+50))

variable {a b c x u t y : ℝ}

theorem damp_pos (y : ℝ) : 0 < damp y := Real.exp_pos _

theorem damp_mesh (hy : |y| ≤ 57) : damp y ≤ 2 := by
  unfold damp
  refine (Real.exp_le_exp.mpr
    (show 0.002*(|y|+50) ≤ 0.214 by linarith only [hy])).trans ?_
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

theorem bell_ratio (hu : |u| ≤ 45) (ht : |t| ≤ 45) (hd : |u-t| ≤ 0.001) (y : ℝ) :
    gauss (y-u) ≤ damp y * gauss (y-t) := by
  have hs : |y-(u+t)/2| ≤ |y|+45 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [abs_add_le u t,hu,ht]
  have he : (u-t)*(y-(u+t)/2) ≤ 0.001*(|y|+45) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hd hs (abs_nonneg _) (by norm_num)
  rw [gauss,gauss,damp,mul_left_comm (Real.exp _),←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [he,abs_nonneg y])) norm_pos.le

theorem point_ratio (hc : |c| ≤ 50) (hx : |x| ≤ 50) (hcx : |x-c| ≤ 0.01)
    (hu : |u| ≤ 45) (ht : |t| ≤ 45) (hd : |u-t| ≤ 0.001) (y : ℝ) :
    sourcePdf c * gauss (y-u) ≤ 1.25*damp y*(sourcePdf x*gauss (y-t)) := by
  have hp := peak_floor hc hx (hcx.trans (by norm_num))
  have h₁ : sourcePdf c ≤ 1.25*sourcePdf x := by linarith only [hp]
  have h₂ := bell_ratio hu ht hd y
  have h₃ : 0 < gauss (y-u) := mul_pos norm_pos (Real.exp_pos _)
  exact (mul_le_mul h₁ h₂ h₃.le (le_trans (sourcePdf_pos _).le h₁)).trans_eq (by ring)

theorem edge_slice (hl : 0.01 ≤ b-a) (hc : c=a ∨ c=b) :
    c ∈ Icc a b ∧ ∃ l, a ≤ l ∧ l+0.01 ≤ b ∧ ∀ x ∈ Icc l (l+0.01), |x-c| ≤ 0.01 := by
  have h : a ≤ b := by linarith only [hl]
  rcases hc with h'|h'
  · subst c
    refine ⟨⟨le_rfl,h⟩,_,le_rfl,by linarith only [hl],?_⟩
    intro x hx
    rw [abs_le]
    constructor <;> linarith only [hx.1,hx.2]
  subst c
  refine ⟨⟨h,le_rfl⟩,b-0.01,by linarith only [hl],by linarith,?_⟩
  intro x hx
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2]

theorem continuous_ratio {p : ℝ → ℝ} (hp : Continuous p)
    (ha : -50 ≤ a) (hb : b ≤ 50) (hl : 0.01 ≤ b-a)
    (hc : c=a ∨ c=b) (hs : ∀ x ∈ Icc a b, |p x| ≤ 45)
    (hu : ∀ x ∈ Icc a b, |x-c| ≤ 0.01 → |p c-p x| ≤ 0.001) (y : ℝ) :
    sourcePdf c*gauss (y-p c) ≤
      125*damp y * ∫ x in a..b, sourcePdf x*gauss (y-p x) := by
  obtain ⟨hc',l,h₁,h₂,h₃⟩ := edge_slice hl hc
  let f := fun x => sourcePdf x*gauss (y-p x)
  have hf : Continuous f := by unfold f sourcePdf sourceShape gauss;fun_prop
  have hpos (x) : 0 ≤ f x := (mul_pos (sourcePdf_pos x) (mul_pos norm_pos (Real.exp_pos _))).le
  have h₀ : l ≤ l+0.01 := by linarith
  have hr : ∀ x ∈ Icc l (l+0.01), f c ≤ 1.25*damp y*f x := by
    intro x hx
    have hh : x ∈ Icc a b := ⟨h₁.trans hx.1,hx.2.trans h₂⟩
    exact point_ratio (abs_le.mpr ⟨ha.trans hc'.1,hc'.2.trans hb⟩)
      (abs_le.mpr ⟨ha.trans hh.1,hh.2.trans hb⟩) (h₃ x hx)
      (hs c hc') (hs x hh) (hu x hh (h₃ x hx)) y
  have ht := intervalIntegral.integral_mono_on (μ:=volume) h₀
    (f:=fun _ => f c) (g:=fun x => 1.25*damp y*f x)
    (continuous_const.intervalIntegrable _ _) ((continuous_const.mul hf).intervalIntegrable _ _) hr
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at ht
  have he := intervalIntegral.integral_mono_interval h₁ h₀ h₂
    (show 0 ≤ᵐ[volume.restrict (Ioc a b)] f from Filter.Eventually.of_forall hpos)
    (hf.intervalIntegrable _ _)
  change f c ≤ 125*damp y * ∫ x in a..b, f x
  linarith only [ht,mul_le_mul_of_nonneg_left he (damp_pos y).le]

end Ellipse

end Wits.Gaussian.V14.Phase
end
end
