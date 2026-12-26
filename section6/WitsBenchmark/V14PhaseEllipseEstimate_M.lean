/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14PhaseEllipseCell
public import WitsBenchmark.V13EndPathABChecked

@[expose] public section

/-! ### V14PhaseEllipseEstimate -/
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

variable {θ y L : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

def filtered (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (y : ℝ) (g : ℝ → ℝ) :=
  sourceIntegral θ v i (fun u => gauss (y-u)*g u)

def meshFiltered (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (y : ℝ) (g : ℝ → ℝ) :=
  ∑ j, moveM θ v (i,j)*(gauss (y-moveU θ v (i,j))*g (moveU θ v (i,j)))

theorem real_source (w : Fin 14 → ℝ) (i : Fin 13) (x : ℝ) :
    complexSource w i x = (sourceW w i x:ℂ) := by
  have hh : complexNode w i x = ((pointW w i x:ℝ):ℂ) := by
    simp only [pointW,complexNode,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div]
  rw [complexSource,hh,sourceW,sourceShape,←mul_assoc]
  push_cast
  rfl

theorem exact_real_likelihood {G : ℂ → ℂ} {g : ℝ → ℝ}
    (hg : ∀ x : ℝ, G x = (g x:ℂ)) (x : ℝ) :
    (complexLikelihood θ v i y x*G (signal θ v i x)).re =
      sourceW (displaced θ v) i x *
        (gauss (y-raised θ v i (pointW (displaced θ v) i x)) *
        g (raised θ v i (pointW (displaced θ v) i x))) := by
  rw [complexLikelihood,real_signal,real_source,hg,←Complex.ofReal_sub,real_phi,
    ←Complex.ofReal_mul,←Complex.ofReal_mul,Complex.ofReal_re,mul_assoc]

theorem relative_size :
    Real.exp 88 / 10^73 < 2/10^35 := by
  have he : Real.exp 88 ≤ (2.719:ℝ)^88 := by
    rw [show (88:ℝ) = (88:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [Real.exp_one_lt_d9]) 88
  exact (div_le_div_of_nonneg_right he (by norm_num)).trans_lt (by norm_num)

theorem close_error (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y-phaseCenter θ i| ≤ 29) {G : ℂ → ℂ} {g : ℝ → ℝ}
    (hG : Differentiable ℂ G) (hg : ∀ x : ℝ, G x = (g x:ℂ))
    (hL : 0 < L) (hb : ∀ t, ‖G (signal θ v i (jouk (circle6 t)))‖ ≤ L) :
    |meshFiltered θ v i y g - filtered θ v i y g| <
      (2/10^35)*L*sourceDensity θ v i y := by
  let F := fun z => complexLikelihood θ v i y z * G (signal θ v i z)
  have hF : Differentiable ℂ F :=
    (likelihood_diff _ _ _ _).mul (hG.comp (signal_diff _ _ _))
  have hq (t : ℝ) : ‖F (jouk (circle6 t))‖ ≤
      Real.exp 88 * sourceDensity θ v i y * L := by
    have hh := relative_likelihood ht hv hy t
    unfold F
    rw [norm_mul]
    exact mul_le_mul hh.le (hb t) (norm_nonneg _) ((norm_nonneg _).trans hh.le)
  have hp : 0 < Real.exp 88 * sourceDensity θ v i y :=
    lt_of_le_of_lt (norm_nonneg _) (relative_likelihood ht hv hy 0)
  have hd : 0 < sourceDensity θ v i y :=
    pos_of_mul_pos_right hp (Real.exp_pos _).le
  have hh := moved_quadrature hF.differentiableOn hq (mul_pos hp hL)
  simp only [F,exact_real_likelihood hg] at hh
  rw [filtered,moved_change ht hv]
  have he : meshFiltered θ v i y g = discreteW (fun x =>
      sourceW (displaced θ v) i x *
        (gauss (y-raised θ v i (pointW (displaced θ v) i x)) *
        g (raised θ v i (pointW (displaced θ v) i x)))) := by
    simp only [meshFiltered,discreteW,moveM,moveU,moveX,mul_assoc]
  rw [he]
  refine hh.trans ?_
  have hm := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right relative_size hL) hd
  linarith only [hm]

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/-! ### V14PhaseEllipseFloor -/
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

variable {θ x y u : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

theorem witness_cell (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y| ≤ 57) :
    ∃ i : Fin 13, ∀ x ∈ Icc (displaced θ v i.castSucc) (displaced θ v i.succ),
      |y-raised θ v i x| ≤ 13 := by
  rcases le_or_gt |y| 44 with hc|hc
  · obtain ⟨i,j,_,hu⟩ := moved_resolution ht hv hc
    have h₁ := (original_geometry ht (still_inside ht hv i j)).2.2.2.1
    have h₂ : |moveU θ v (i,j)-phaseCenter θ i| < 0.20 := by
      change |realSignal θ i (moveX θ v i j)+lifted v i-phaseCenter θ i| < 0.20
      rw [add_sub_right_comm]
      exact (abs_add_le _ _).trans_lt (by linarith only [h₁,lift_size hv i])
    refine ⟨i,fun x hx => ?_⟩
    have h₃ := (raised_band ht hv hx).2
    rw [abs_sub_comm] at h₃
    refine (abs_sub_le _ (phaseCenter θ i) _).trans ?_
    linarith only [hu,h₂,h₃,abs_sub_le y (moveU θ v (i,j)) (phaseCenter θ i)]
  obtain ⟨hl,hr⟩ := abs_le.mp hy
  rcases lt_abs.mp hc with ha|ha
  · refine ⟨12,fun x hx => ?_⟩
    have hb := (displaced_geometry ht hv hx).2
    rw [abs_le]
    constructor <;> linarith only [ha,hr,hb.2.2 rfl,(abs_lt.mp hb.1).2]
  refine ⟨0,fun x hx => ?_⟩
  have hb := (displaced_geometry ht hv hx).2
  rw [abs_le]
  constructor <;> linarith only [ha,hl,hb.2.1 rfl,(abs_lt.mp hb.1).1]

theorem point_floor (hx : |x| ≤ 50) (hu : |y-u| ≤ 13) :
    10*Real.exp (-181) < sourcePdf x*gauss (y-u) := by
  have h₁ : -(50:ℝ) ≤ -(x^2/50) := by
    nlinarith only [(abs_le.mp hx).1,(abs_le.mp hx).2]
  have h₂ : -(85:ℝ) ≤ -((y-u)^2/2) := by
    nlinarith only [(abs_le.mp hu).1,(abs_le.mp hu).2]
  have he : 10 < unitFactor/5*unitFactor*Real.exp 46 := by
    have hg : (2.718:ℝ)^46 ≤ Real.exp 46 := by simpa using exp_lower_nat 46
    have hh : 0.03 ≤ unitFactor/5 * unitFactor := by nlinarith only [normal_hull.1]
    exact lt_of_lt_of_le (by norm_num) (mul_le_mul hh hg (by positivity)
      (by linarith only [hh]))
  refine (mul_lt_mul_of_pos_right he (Real.exp_pos _)).trans_le ?_
  rw [sourcePdf,sourceShape,gauss,mul_assoc (_ / 5 * _),←Real.exp_add,mul_mul_mul_comm
    (unitFactor/5) (Real.exp _),←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [h₁,h₂])) (by have := norm_pos; positivity)

def density (θ : ℝ) (v : Fin 14 → ℝ) (y : ℝ) := ∑ i, sourceDensity θ v i y

theorem density_nonneg (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (y : ℝ) (i : Fin 13) : 0 ≤ sourceDensity θ v i y := by
  exact intervalIntegral.integral_nonneg (proper_interval ht hv i).le fun x _ =>
    (mul_pos (sourcePdf_pos x) (mul_pos norm_pos (Real.exp_pos _))).le

theorem continuous_floor (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y| ≤ 57) : Real.exp (-182) < density θ v y := by
  obtain ⟨i,hi⟩ := witness_cell ht hv hy
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f:=fun i => sourceDensity θ v i y)
    (fun j _ => density_nonneg ht hv _ j) (Finset.mem_univ i))
  let a := displaced θ v i.castSucc
  let b := displaced θ v i.succ
  let f := fun x => sourcePdf x*gauss (y-raised θ v i x)
  have hf : Continuous f := by
    have := real_continuous θ v i
    unfold f sourcePdf sourceShape gauss
    fun_prop
  have hp (x) : 0 ≤ f x := (mul_pos (sourcePdf_pos x) (mul_pos norm_pos (Real.exp_pos _))).le
  have hr : a+0.1 ≤ b := by
    have hl : 6.57 < b-a := moved_width ht hv i
    linarith only [hl]
  have hl : a ≤ a+0.1 := by linarith
  have hh : ∀ x ∈ Icc a (a+0.1), 10*Real.exp (-181) ≤ f x := by
    intro x hx
    exact (point_floor
      (abs_le.mpr ⟨(abs_le.mp (cut_bound ht hv i.castSucc)).1.trans hx.1,
        (hx.2.trans hr).trans (abs_le.mp (cut_bound ht hv i.succ)).2⟩)
      (hi x ⟨hx.1,hx.2.trans hr⟩)).le
  have h₁ := intervalIntegral.integral_mono_on (μ:=volume) hl
    (f:=fun _ => 10*Real.exp (-181)) (g:=f)
    (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _) hh
  rw [intervalIntegral.integral_const,smul_eq_mul] at h₁
  have h₂ := intervalIntegral.integral_mono_interval (le_refl a) hl hr
    (show 0 ≤ᵐ[volume.restrict (Ioc a b)] f from Filter.Eventually.of_forall hp)
    (hf.intervalIntegrable _ _)
  change Real.exp (-182) < ∫ x in a..b, f x
  linarith only [h₁,h₂,Real.exp_lt_exp.mpr (show (-182:ℝ)< -181 by norm_num)]

end Ellipse

end Wits.Gaussian.V14.Phase
end
end
