/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP55MergedIntegral
public import Wits.RmsCalc
public import WitsBenchmark.V11RmsTails
public import WitsBenchmark.V11RmsMirror
public import Wits.ResolutionScale
public import Wits.Entire
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

-- V14AdjacentBudget.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Local.Scatter Observe
def priceFn (μ : Measure ℝ) (y : ℝ) := ∫ u, panel (y-u)*gaussianPDFReal u 1 y ∂μ
def budget (μ : Measure ℝ) (v y : ℝ) :=
  panel (y-v)*gaussianPDFReal v 1 y+(priceFn μ y/density μ y)*gaussianPDFReal v 1 y
def feeFn (μ : Measure ℝ) (u v y : ℝ) := (panel (y-u)+panel (y-v))*overlap μ u v y

theorem weight_meas : Measurable (fun w : ℝ × ℝ => panel (w.2-w.1)*gaussianPDFReal w.1 1 w.2) := by
  unfold panel gaussianPDFReal;fun_prop

theorem price_meas (μ : Measure ℝ) [IsProbabilityMeasure μ] : Measurable (priceFn μ) :=
  weight_meas.stronglyMeasurable.integral_prod_left'.measurable

theorem budget_meas (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measurable (fun w : ℝ × ℝ => budget μ w.1 w.2) := by
  have h0 := (dct μ).measurable
  have h1 := price_meas μ
  unfold budget panel gaussianPDFReal
  fun_prop

theorem fee_meas (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ) :
    Measurable (fun w : ℝ × ℝ => feeFn μ w.1 v w.2) := by
  have h0 := (dct μ).measurable
  unfold feeFn panel overlap gaussianPDFReal
  fun_prop

theorem price_pos (μ : Measure ℝ) (y : ℝ) : 0 ≤ priceFn μ y :=
  integral_nonneg fun _ => mul_nonneg (panel_pos _) (gaussianPDFReal_nonneg ..)

theorem budget_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (v y : ℝ) :
    0 ≤ budget μ v y :=
  add_nonneg (mul_nonneg (panel_pos _) (gaussianPDFReal_nonneg ..))
    (mul_nonneg (div_nonneg (price_pos _ _) (density_pos _ _).le) (gaussianPDFReal_nonneg ..))

theorem fee_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (u v y : ℝ) :
    0 ≤ feeFn μ u v y := mul_nonneg (add_nonneg (panel_pos _) (panel_pos _)) (overlap_pos _ _ _ _)

theorem price_weight (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun w : ℝ × ℝ => panel (w.2-w.1)*gaussianPDFReal w.1 1 w.2) (μ.prod volume) := by
  have hi : Integrable panel noise := (integrable_const 4).add ((Transfer.noise_int 4).const_mul 4)
  have hm : Measurable (fun w : ℝ × ℝ => panel w.2) := by unfold panel;fun_prop
  have hh : Integrable (fun w : ℝ × ℝ => panel w.2) (μ.prod noise) :=
    (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨.of_forall fun _ => hi,
      integrable_const (∫ y, ‖panel y‖ ∂noise)⟩
  exact (Transfer.wt_iff measurable_id hm).mp hh

theorem price_tonelli (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∀ᵐ y : ℝ, Integrable (fun u => panel (y-u)*gaussianPDFReal u 1 y) μ) ∧
      Integrable (priceFn μ) := by
  have h := (integrable_prod_iff' weight_meas.aestronglyMeasurable).mp (price_weight μ)
  simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (panel_pos _) (gaussianPDFReal_nonneg ..))] at h
  exact h

theorem budget_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun w : ℝ × ℝ => budget μ w.1 w.2) (μ.prod volume) := by
  apply (integrable_prod_iff' (budget_meas μ).aestronglyMeasurable).mpr
  obtain ⟨hi,hj⟩ := price_tonelli μ
  have hh : ∀ᵐ y : ℝ, Integrable (fun v => budget μ v y) μ ∧
      (∫ v, ‖budget μ v y‖ ∂μ) = priceFn μ y+priceFn μ y := by
    filter_upwards [hi] with y hy
    refine ⟨hy.add ((gaussian_int μ y).const_mul _),?_⟩
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (budget_pos _ _ _),budget]
    rw [integral_add hy ((gaussian_int μ y).const_mul _),integral_const_mul,← density,
      div_mul_cancel₀ _ (density_pos μ y).ne']
    rfl
  exact ⟨hh.mono (fun _ h => h.1),(hj.add hj).congr (hh.mono fun _ h => h.2.symm)⟩

theorem fee_unit (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ) :
    ∀ᵐ y : ℝ, Integrable (fun u => feeFn μ u v y) μ ∧
      (∫ u, ‖feeFn μ u v y‖ ∂μ)=budget μ v y := by
  filter_upwards [(price_tonelli μ).1] with y hy
  let c := gaussianPDFReal v 1 y/density μ y
  have he (u : ℝ) : feeFn μ u v y =
      c*(panel (y-u)*gaussianPDFReal u 1 y+panel (y-v)*gaussianPDFReal u 1 y) := by
    unfold c feeFn overlap;ring
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (fee_pos _ _ _ _),he]
  refine ⟨(hy.add ((gaussian_int μ y).const_mul _)).const_mul _,?_⟩
  rw [integral_const_mul,integral_add hy ((gaussian_int μ y).const_mul _),
    integral_const_mul,← density,← priceFn,budget]
  have hd := density_pos μ y
  unfold c
  field_simp
  ring
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentSlice.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Local.Scatter Observe
set_option maxHeartbeats 420000

theorem interaction_meas (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measurable (fun w : (ℝ × ℝ) × ℝ => interaction μ w.1.1 w.1.2 w.2) := by
  have h0 := (dct μ).measurable
  have h1 : Measurable (fun w : ℝ × ℝ => gaussianPDFReal w.1 1 w.2) := by
    unfold gaussianPDFReal;fun_prop
  have h2 : Measurable (fun w : ℝ × ℝ => poly w.1 w.2) := by unfold poly;fun_prop
  have h3 : Measurable (fun w : (ℝ × ℝ) × ℝ => (w.1.1,w.2)) := by fun_prop
  have h4 : Measurable (fun w : (ℝ × ℝ) × ℝ => (w.1.2,w.2)) := by fun_prop
  have h5 : Measurable (fun w : (ℝ × ℝ) × ℝ => (w.2-w.1.1,w.1.2-w.2)) := by fun_prop
  exact (((h1.comp h3).mul (h1.comp h4)).div (h0.comp measurable_snd)).mul (h2.comp h5)

theorem energy_meas (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measurable (fun w : ℝ × ℝ => energy μ w.1 w.2) :=
  (interaction_meas μ).stronglyMeasurable.integral_prod_right'.measurable

theorem fee_slice (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ)
    (hv : Integrable (budget μ v)) :
    Integrable (fun w : ℝ × ℝ => feeFn μ w.1 v w.2) (μ.prod volume) := by
  apply (integrable_prod_iff' (fee_meas μ v).aestronglyMeasurable).mpr
  have hh := fee_unit μ v
  exact ⟨hh.mono (fun _ h => h.1),hv.congr (hh.mono (fun _ h => h.2.symm))⟩

theorem section_meas (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ) :
    Measurable (fun w : ℝ × ℝ => interaction μ w.1 v w.2) := by
  have hh := (interaction_meas μ).comp
    (show Measurable (fun w : ℝ × ℝ => ((w.1,v),w.2)) by fun_prop)
  simp only [Function.comp_def] at hh
  exact hh

theorem interaction_slice (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ)
    (hv : Integrable (budget μ v)) :
    Integrable (fun w : ℝ × ℝ => interaction μ w.1 v w.2) (μ.prod volume) := by
  have hm := section_meas μ v
  apply (fee_slice μ v hv).mono' hm.aestronglyMeasurable
  exact .of_forall fun w => by rw [Real.norm_eq_abs];exact interaction_bound μ w.1 v w.2
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentScore.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Local.Scatter Observe

theorem L_size (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    |Observe.L μ y| ≤ 2*(1+deriv (post μ) y+(sc μ y)^2) := by
  have hd : 0 ≤ deriv (post μ) y := by
    rw [(posterior_variance μ y).deriv]
    exact div_nonneg (loss_nonneg _ _ _) (Zpos _ _).le
  unfold Observe.L Stability.scoreL
  exact abs_le.mpr ⟨by linarith [sq_nonneg (sc μ y)], by linarith [sq_nonneg (sc μ y)]⟩

theorem panel_L (x y : ℝ) : |y| *(2*(1+x^2)) ≤ panel x+panel y := by
  unfold panel
  linarith only [sq_nonneg (|y|-(1+x^2)),sq_abs y,sq_nonneg (x^2-1),sq_nonneg (y^2-1),sq_nonneg (x^2),sq_nonneg (y^2)]

def coefficientL (μ : Measure ℝ) (v y u : ℝ) := |v-y| *(2*(1+(u-y)^2))*overlap μ u v y

theorem L_factor (μ : Measure ℝ) [IsProbabilityMeasure μ] (v y : ℝ) :
    Integrable (coefficientL μ v y) μ ∧
    (∫ u, coefficientL μ v y u ∂μ) =
      |v-y| *(2*(1+deriv (post μ) y+(sc μ y)^2))*gaussianPDFReal v 1 y := by
  let c := |v-y| *2*unitFactor*gaussianPDFReal v 1 y/density μ y
  have he (u : ℝ) : coefficientL μ v y u =
      c*(Wits.Gaussian.W y u+(u-y)^2*Wits.Gaussian.W y u) := by
    rw [coefficientL,overlap,normalize u]
    unfold c
    ring
  have hi := Zint μ y
  have hj := loss_int μ y y
  rw [funext he]
  refine ⟨(hi.add hj).const_mul _,?_⟩
  rw [integral_const_mul,integral_add hi hj,← Z,← loss,← post_mismatch]
  have hz := Zpos μ y
  have hu := norm_pos
  unfold c sc
  rw [density_eq]
  field_simp
  ring

theorem L_dom (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ) :
    ∀ᵐ y : ℝ, ‖(v-y)*Observe.L μ y*gaussianPDFReal v 1 y‖ ≤ budget μ v y := by
  filter_upwards [fee_unit μ v] with y hy
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (gaussianPDFReal_nonneg ..),← hy.2]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (L_size μ y) (abs_nonneg _)) (gaussianPDFReal_nonneg ..)) ?_
  rw [← (L_factor μ v y).2]
  apply integral_mono (L_factor μ v y).1 hy.1.norm
  intro u
  simp only [Real.norm_eq_abs,abs_of_nonneg (fee_pos _ _ _ _)]
  have he := panel_L (u-y) (v-y)
  rw [show panel (u-y) = panel (y-u) by unfold panel; ring,
      show panel (v-y) = panel (y-v) by unfold panel; ring] at he
  exact mul_le_mul_of_nonneg_right he (overlap_pos _ _ _ _)
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentRoots.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

variable {ρ ξ : Measure ℝ} [IsFiniteMeasure ρ] [IsFiniteMeasure ξ]

def rootMass (ρ : Measure ℝ) (y : ℝ) := ∫ u, Real.sqrt (gaussianPDFReal u 1 y) ∂ρ

theorem section_int (ρ : Measure ℝ) [IsFiniteMeasure ρ] (y : ℝ) :
    Integrable (fun u => gaussianPDFReal u 1 y) ρ := by
  simp_rw [normalize]
  apply Integrable.const_mul
  apply (integrable_const (1:ℝ)).mono' (Wcont y).aestronglyMeasurable
  exact .of_forall fun u => by rw [Real.norm_eq_abs,abs_of_pos (Wpos y u)];exact Wle y u

theorem root_cs (ρ : Measure ℝ) [IsFiniteMeasure ρ] (y : ℝ) :
    Integrable (fun u => Real.sqrt (gaussianPDFReal u 1 y)) ρ ∧
    rootMass ρ y ≤ Real.sqrt (ρ.real univ*density ρ y) := by
  have hm : Measurable (fun u => Real.sqrt (gaussianPDFReal u 1 y)) := by
    unfold gaussianPDFReal
    fun_prop
  have hi : Integrable (fun u => Real.sqrt (gaussianPDFReal u 1 y)^2) ρ := by
    simp_rw [Real.sq_sqrt (gaussianPDFReal_nonneg ..)]
    exact section_int _ _
  have hh := Transfer.cs (f:=fun _ => 1) (integrable_const _) hi measurable_const hm
  simp only [one_mul,one_pow,Real.sq_sqrt (gaussianPDFReal_nonneg ..),integral_const,
    smul_eq_mul,mul_one] at hh
  exact ⟨hh.1,Real.le_sqrt_of_sq_le hh.2⟩

theorem density_pair (hs : ρ+ξ ≤ μ) (y : ℝ) :
    density ρ y+density ξ y ≤ density μ y := by
  unfold density
  rw [←integral_add_measure (section_int ρ y) (section_int ξ y)]
  exact integral_mono_measure hs (.of_forall fun _ => gaussianPDFReal_nonneg ..) (section_int _ _)

theorem root_factor (hs : ρ+ξ ≤ μ) (y : ℝ) :
    rootMass ρ y*rootMass ξ y / density μ y ≤ Real.sqrt (ρ.real univ*ξ.real univ)/2 := by
  have hp := density_pos μ y
  have hl : 0 ≤ density ρ y := integral_nonneg (fun _ => gaussianPDFReal_nonneg ..)
  have hr : 0 ≤ density ξ y := integral_nonneg (fun _ => gaussianPDFReal_nonneg ..)
  have hu : 0 ≤ ρ.real univ := measureReal_nonneg
  have hv : 0 ≤ ξ.real univ := measureReal_nonneg
  have hh : Real.sqrt (density ρ y*density ξ y) ≤ density μ y/2 := by
    apply (Real.sqrt_le_iff).mpr
    have hm := pow_le_pow_left₀ (add_nonneg hl hr) (density_pair hs y) 2
    exact ⟨by positivity, by linarith only [hm,sq_nonneg (density ρ y-density ξ y)]⟩
  rw [div_le_iff₀ hp]
  refine le_trans (mul_le_mul (root_cs ρ y).2 (root_cs ξ y).2
    (integral_nonneg (fun _ => Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) ?_
  rw [← Real.sqrt_mul (mul_nonneg hu hl),mul_mul_mul_comm,Real.sqrt_mul (mul_nonneg hu hv)]
  exact (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)).trans_eq (by ring)

theorem roots (hs : ρ+ξ ≤ μ) (y : ℝ) :
    (∫ u, ∫ v, Real.sqrt (gaussianPDFReal u 1 y*gaussianPDFReal v 1 y) / density μ y ∂ξ ∂ρ) ≤
      Real.sqrt (ρ.real univ*ξ.real univ)/2 := by
  simp_rw [Real.sqrt_mul (gaussianPDFReal_nonneg ..), integral_div,integral_const_mul]
  rw [integral_mul_const]
  exact root_factor hs y
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentDensity.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def firstKernel (y u : ℝ) := (u-y)*gaussianPDFReal u 1 y
def secondKernel (y u : ℝ) := ((u-y)^2-1)*gaussianPDFReal u 1 y

theorem first_bound (y u : ℝ) : ‖firstKernel y u‖ ≤ unitFactor := by
  rw [firstKernel,normalize,mul_left_comm,Real.norm_eq_abs,abs_mul,abs_of_pos norm_pos,
    abs_mul,abs_of_pos (Wpos y u)]
  exact mul_le_of_le_one_right norm_pos.le (weighted_abs y u)

theorem second_bound (y u : ℝ) : ‖secondKernel y u‖ ≤ unitFactor*3 := by
  rw [secondKernel,normalize,mul_left_comm,Real.norm_eq_abs,abs_mul,abs_of_pos norm_pos]
  apply mul_le_mul_of_nonneg_left _ norm_pos.le
  rw [abs_le]
  constructor <;> linarith only [weighted_sq y u,Wle y u,
    mul_nonneg (sq_nonneg (u-y)) (Wpos y u).le,(Wpos y u).le]

theorem first_int (ρ : Measure ℝ) [IsFiniteMeasure ρ] (y : ℝ) :
    Integrable (firstKernel y) ρ :=
  (integrable_const _).mono' (by apply Measurable.aestronglyMeasurable;unfold firstKernel gaussianPDFReal;fun_prop) (.of_forall (first_bound y))

theorem second_int (ρ : Measure ℝ) [IsFiniteMeasure ρ] (y : ℝ) :
    Integrable (secondKernel y) ρ :=
  (integrable_const _).mono' (by apply Measurable.aestronglyMeasurable;unfold secondKernel gaussianPDFReal;fun_prop) (.of_forall (second_bound y))

theorem first_deriv (ρ : Measure ℝ) [IsFiniteMeasure ρ] (y : ℝ) :
    HasDerivAt (density ρ) (∫ u, firstKernel y u ∂ρ) y := by
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=ρ)
    (F:=fun y u => gaussianPDFReal u 1 y) (F':=firstKernel) (bound:=fun _ => unitFactor)
    (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1)) (.of_forall fun t => (section_int ρ t).aestronglyMeasurable)
    (section_int ρ y) (first_int ρ y).aestronglyMeasurable
    (.of_forall fun u t _ => first_bound t u) (integrable_const _) ?_).2
  refine .of_forall fun u t _ => ?_
  simp_rw [firstKernel,normalize]
  convert (WD t u).const_mul unitFactor using 1
  ring

theorem second_deriv (ρ : Measure ℝ) [IsFiniteMeasure ρ] (y : ℝ) :
    HasDerivAt (deriv (density ρ)) (∫ u, secondKernel y u ∂ρ) y := by
  rw [show deriv (density ρ) = fun y => ∫ u, firstKernel y u ∂ρ from
    funext (fun y => (first_deriv ρ y).deriv)]
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=ρ)
    (F:=firstKernel) (F':=secondKernel) (bound:=fun _ => unitFactor*3)
    (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1)) (.of_forall fun t => (first_int ρ t).aestronglyMeasurable)
    (first_int ρ y) (second_int ρ y).aestronglyMeasurable
    (.of_forall fun u t _ => second_bound t u) (integrable_const _) ?_).2
  refine .of_forall fun u t _ => ?_
  simp_rw [firstKernel,secondKernel,normalize]
  convert ((hasDerivAt_id' t).const_sub u).mul ((WD t u).const_mul unitFactor) using 1
  ring

theorem wronskian (μ ρ ξ : Measure ℝ) [IsFiniteMeasure ρ] [IsFiniteMeasure ξ] (y : ℝ) :
    (∫ v, ∫ u, interaction μ u v y ∂ρ ∂ξ) =
      (deriv (deriv (density ρ)) y*deriv (density ξ) y -
       deriv (density ρ) y*deriv (deriv (density ξ)) y)/density μ y := by
  have he (u v : ℝ) : interaction μ u v y =
      (secondKernel y u*firstKernel y v-firstKernel y u*secondKernel y v)/density μ y := by
    unfold interaction overlap poly firstKernel secondKernel
    ring
  simp_rw [he,integral_div,
    integral_sub ((second_int ρ y).mul_const _) ((first_int ρ y).mul_const _),integral_mul_const]
  rw [integral_sub ((first_int ξ y).const_mul _) ((second_int ξ y).const_mul _),
    integral_const_mul,integral_const_mul,(first_deriv ρ y).deriv,(first_deriv ξ y).deriv,
    (second_deriv ρ y).deriv,(second_deriv ξ y).deriv]
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentAssembly.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

section
open Local.Scatter Observe

theorem energy_average (hi : Integrable (fun u => u^2) μ) :
    ∀ᵐ v ∂μ, (∫ u, energy μ u v ∂μ) = -deriv (R (post μ)) v := by
  have hb := (integrable_prod_iff (budget_meas μ).aestronglyMeasurable).mp (budget_integrable μ)
  filter_upwards [hb.1] with v hv
  have hm : Measurable (tiltForce μ v) := by
    have h0 := (post_cont μ).measurable
    have h1 := measurable_deriv (post μ)
    unfold tiltForce sc
    fun_prop
  rw [← (avg_force hi v).1.2,Transfer.shift v hm]
  unfold energy
  rw [integral_integral_swap (f:=fun u y => interaction μ u v y) (interaction_slice μ v hv)]
  exact integral_congr_ae (.of_forall fun y => (interaction_average μ v y).2)
end

section
open Local.Scatter Observe

theorem energy_int (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun w : ℝ × ℝ => energy μ w.1 w.2) (μ.prod μ) := by
  apply (integrable_prod_iff' (energy_meas μ).aestronglyMeasurable).mpr
  obtain ⟨hi,hj⟩ := (integrable_prod_iff (budget_meas μ).aestronglyMeasurable).mp
      (budget_integrable μ)
  refine ⟨hi.mono (fun v hv => (interaction_slice μ v hv).integral_prod_left),?_⟩
  apply hj.mono' (energy_meas μ).stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
  filter_upwards [hi] with v hv
  have hF := fee_slice μ v hv
  have hK := interaction_slice μ v hv
  have he : (∫ y, ‖budget μ v y‖) = (∫ t, feeFn μ t.1 v t.2 ∂μ.prod volume) := by
    rw [integral_prod_symm _ hF]
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (budget_pos _ _ _)]
    apply integral_congr_ae
    filter_upwards [fee_unit μ v] with y hy
    simpa only [Real.norm_eq_abs,abs_of_nonneg (fee_pos _ _ _ _)] using hy.2.symm
  rw [he,integral_prod _ hF,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  apply integral_mono_ae hK.integral_prod_left.norm hF.integral_prod_left
  filter_upwards [(integrable_prod_iff hK.aestronglyMeasurable).mp hK |>.1,
    (integrable_prod_iff hF.aestronglyMeasurable).mp hF |>.1] with u hu hu'
  refine norm_integral_le_integral_norm _ |>.trans (integral_mono hu.norm hu' ?_)
  intro y
  change ‖interaction μ u v y‖ ≤ _
  rw [Real.norm_eq_abs]
  exact interaction_bound μ u v y
end

section
variable {ρ ξ : Measure ℝ} [IsFiniteMeasure ρ] [IsFiniteMeasure ξ]

theorem energy_restrict (hr : ρ ≤ μ) (hl : ξ ≤ μ) :
    Integrable (fun w : ℝ × ℝ => energy μ w.1 w.2) (ρ.prod ξ) := by
  have hm := (energy_meas μ).stronglyMeasurable
  obtain ⟨hi,hj⟩ := (integrable_prod_iff' hm.aestronglyMeasurable).mp (energy_int μ)
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨?_,?_⟩
  · filter_upwards [ae_mono hl hi] with _ h using h.mono_measure hr
  apply (hj.mono_measure hl).mono' hm.norm.integral_prod_left'.aestronglyMeasurable
  filter_upwards [ae_mono hl hi] with v hv
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact integral_mono_measure hr (by exact .of_forall fun _ => norm_nonneg _) hv.norm

theorem self_zero (hr : ρ ≤ μ) : (∫ v, ∫ u, energy μ u v ∂ρ ∂ρ)=0 := by
  have hh := integral_integral_swap (f:=energy μ) (energy_restrict hr hr)
  have he : (∫ v, ∫ u, energy μ u v ∂ρ ∂ρ)= -(∫ u, ∫ v, energy μ u v ∂ρ ∂ρ) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with v
    rw [← integral_neg]
    exact integral_congr_ae (.of_forall fun u => energy_flip μ v u)
  linarith

theorem cancellation (hs : μ = ρ+ξ) (hi : Integrable (fun u => u^2) μ) :
    (∫ v, ∫ u, energy μ u v ∂ρ ∂ξ) = ∫ v, -deriv (R (post μ)) v ∂ξ := by
  have hr : ρ ≤ μ := by rw [hs];exact le_add_of_nonneg_right bot_le
  have hl : ξ ≤ μ := by rw [hs];exact le_add_of_nonneg_left bot_le
  have h0 := (integrable_prod_iff' (energy_meas μ).aestronglyMeasurable).mp (energy_int μ)
  have he : ∀ᵐ v ∂ξ, -deriv (R (post μ)) v =
      (∫ u, energy μ u v ∂ρ)+(∫ u, energy μ u v ∂ξ) := by
    filter_upwards [ae_mono hl (energy_average hi),ae_mono hl h0.1] with v hv hx
    rw [← hv]
    exact (congrArg (fun m => ∫ u, energy μ u v ∂m) hs).trans
      (integral_add_measure (hx.mono_measure hr) (hx.mono_measure hl))
  rw [integral_congr_ae he,integral_add (energy_restrict hr hl).integral_prod_right
    (energy_restrict hl hl).integral_prod_right,self_zero hl,add_zero]
end

section
open Observe

abbrev leftPart (p : Parameters) (T : ℝ → ℝ) (c : ℝ) :=
  (p.source.restrict (Iio c)).map T
abbrev rightPart (p : Parameters) (T : ℝ → ℝ) (c : ℝ) :=
  (p.source.restrict (Ioi c)).map T

theorem split_signals (ht : Remote.Policy p T h) (c : ℝ) :
    p.source.map T = leftPart p T c + rightPart p T c := by
  rw [leftPart,rightPart,← Measure.map_add _ _ ht.adm.sig,add_comm,
    Measure.restrict_congr_set Iio_ae_eq_Iic,← compl_Ioi,
    Measure.restrict_add_restrict_compl measurableSet_Ioi]

theorem zero_trial (ht : Remote.Policy p T h) (hk : p.k^2=0.04) (x : ℝ) :
    |T x| ≤ |x|+Real.sqrt (x^2+R h 0/0.04) := by
  have hh := ht.opt x 0
  rw [hk,row,row] at hh
  have hn : 0 ≤ R h (T x) := integral_nonneg (fun _ => sq_nonneg _)
  have hp : 0 ≤ R h 0 := integral_nonneg (fun _ => sq_nonneg _)
  have he : |T x-x| ≤ Real.sqrt (x^2+R h 0/0.04) := by
    apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
    rw [sq_abs,show R h 0/0.04=25*R h 0 by ring]
    linarith only [hh,hn]
  exact (show |T x| ≤ |x|+|T x-x| by simpa using abs_add_le x (T x-x)).trans
    (add_le_add le_rfl he)

theorem force_at (ht : Remote.Policy p T h) (hk : p.k^2=0.04) (x : ℝ) :
    -deriv (R (post (p.source.map T))) (T x)=0.08*(T x-x) := by
  letI : IsProbabilityMeasure (p.source.map T) :=
    (Measure.isProbabilityMeasure_map_iff ht.adm.sig.aemeasurable).mpr inferInstance
  have hi := (signal_moment p.source_moment.1 ht.adm).2.1
  have ho := ht.opt x
  rw [hk,ht.fit] at ho
  have hh := Wits.stationary ho
    ((risk_derivative (post_cont _) (Real.sqrt_nonneg _) (post_growth hi) (T x)).differentiableAt.hasDerivAt)
  linarith only [hh]

theorem force_int (ht : Remote.Policy p T h) (hk : p.k^2=0.04) (c : ℝ) :
    0.08*Geo.tail p c*averageForce p T c =
      ∫ v, -deriv (R (post (p.source.map T))) v ∂rightPart p T c := by
  rw [rightPart,integral_map ht.adm.sig.aemeasurable
    (measurable_deriv _).fun_neg.aestronglyMeasurable,averageForce,Geo.conditional_formula]
  simp_rw [force_at ht hk]
  rw [integral_const_mul]
  field_simp [(Geo.tpos p c).ne']

theorem force (ht : Remote.Policy p T h) (hk : p.k^2=0.04) (c : ℝ) :
    averageForce p T c = 1/(0.08*Geo.tail p c) *
      ∫ v, ∫ u, (∫ y, interaction (p.source.map T) u v y) ∂leftPart p T c ∂rightPart p T c := by
  letI : IsProbabilityMeasure (p.source.map T) :=
    (Measure.isProbabilityMeasure_map_iff ht.adm.sig.aemeasurable).mpr inferInstance
  have hi := (signal_moment p.source_moment.1 ht.adm).2.1
  change averageForce p T c = 1/(0.08*Geo.tail p c) *
    ∫ v, ∫ u, energy (p.source.map T) u v ∂leftPart p T c ∂rightPart p T c
  rw [cancellation (split_signals ht c) hi,← force_int ht hk c]
  field_simp [(Geo.tpos p c).ne']
end

section
variable {ρ ξ : Measure ℝ} [IsFiniteMeasure ρ] [IsFiniteMeasure ξ]

def activity (μ ρ : Measure ℝ) (v y : ℝ) := ∫ u, interaction μ u v y ∂ρ
def pairSum (μ ρ ξ : Measure ℝ) (y : ℝ) := ∫ v, activity μ ρ v y ∂ξ

omit [IsProbabilityMeasure μ] [IsFiniteMeasure ρ] in
theorem restrict_first {τ : Measure ℝ} [SFinite τ]
    {F : ℝ × ℝ → ℝ} (hm : Measurable F)
    (hr : ρ ≤ μ) (hi : Integrable F (μ.prod τ)) : Integrable F (ρ.prod τ) := by
  obtain ⟨hh,hj⟩ := (integrable_prod_iff hm.aestronglyMeasurable).mp hi
  exact (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_mono hr hh,hj.mono_measure hr⟩

omit [IsFiniteMeasure ξ] in
theorem budget_test {F : ℝ × ℝ → ℝ} (hm : Measurable F) (hr : ξ ≤ μ)
    (h : ∀ v, ∀ᵐ y : ℝ, ‖F (v,y)‖ ≤ budget μ v y) : Integrable F (ξ.prod volume) := by
  apply restrict_first hm hr
  apply (budget_integrable μ).mono' hm.aestronglyMeasurable
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm (budget_meas μ))).mpr
    (.of_forall h)

theorem activity_meas (μ ρ : Measure ℝ) [IsProbabilityMeasure μ] [IsFiniteMeasure ρ] :
    Measurable (fun w : ℝ × ℝ => activity μ ρ w.1 w.2) := by
  have hm := (interaction_meas μ).comp
    (show Measurable (fun w : ℝ × (ℝ × ℝ) => ((w.1,w.2.1),w.2.2)) by fun_prop)
  simp only [Function.comp_def] at hm
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

omit [IsFiniteMeasure ξ] in
theorem activity_int (hr : ρ ≤ μ) (hl : ξ ≤ μ) :
    Integrable (fun w : ℝ × ℝ => activity μ ρ w.1 w.2) (ξ.prod volume) := by
  apply budget_test (activity_meas μ ρ) hl
  intro v
  filter_upwards [fee_unit μ v] with y hy
  rw [← hy.2,activity]
  have hi := (interaction_average μ v y).1.mono_measure hr
  refine (norm_integral_le_integral_norm (fun u => interaction μ u v y)).trans ?_
  refine (integral_mono hi.norm (hy.1.mono_measure hr).norm ?_).trans
    (integral_mono_measure hr (.of_forall fun _ => norm_nonneg _) hy.1.norm)
  intro u
  simp only [Real.norm_eq_abs,abs_of_nonneg (fee_pos _ _ _ _)]
  exact interaction_bound _ _ _ _

theorem energy_pair (hr : ρ ≤ μ) (hl : ξ ≤ μ) :
    Integrable (pairSum μ ρ ξ) ∧
    (∫ v, ∫ u, energy μ u v ∂ρ ∂ξ) = ∫ y, pairSum μ ρ ξ y := by
  have hi := activity_int hr hl
  refine ⟨hi.integral_prod_right,?_⟩
  unfold pairSum
  rw [← integral_integral_swap (f:=activity μ ρ) hi]
  apply integral_congr_ae
  have hh := (integrable_prod_iff (budget_meas μ).aestronglyMeasurable).mp (budget_integrable μ)
  filter_upwards [ae_mono hl hh.1] with v hv
  have hm := section_meas μ v
  exact integral_integral_swap (f:=fun u y => interaction μ u v y)
    (restrict_first hm hr (interaction_slice μ v hv))
end

section
open Observe

theorem observation_D (ht : Remote.Policy p T h) (hk : p.k^2=0.04) (c : ℝ) :
    0.08*Geo.tail p c*averageForce p T c =
    ∫ y, (deriv (deriv (density (leftPart p T c))) y*deriv (density (rightPart p T c)) y -
      deriv (density (leftPart p T c)) y*deriv (deriv (density (rightPart p T c))) y) /
        density (p.source.map T) y := by
  letI : IsProbabilityMeasure (p.source.map T) :=
    (Measure.isProbabilityMeasure_map_iff ht.adm.sig.aemeasurable).mpr inferInstance
  have hi := (signal_moment p.source_moment.1 ht.adm).2.1
  have hr : leftPart p T c ≤ p.source.map T := by
    rw [split_signals ht c]
    exact le_add_of_nonneg_right bot_le
  have hl : rightPart p T c ≤ p.source.map T := by
    rw [split_signals ht c]
    exact le_add_of_nonneg_left bot_le
  rw [force_int ht hk,← cancellation (split_signals ht c) hi,(energy_pair hr hl).2]
  exact integral_congr_ae (.of_forall fun y => wronskian _ _ _ _)

theorem score_ratio (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    sc μ y = deriv (density μ) y / density μ y ∧
    deriv (sc μ) y = deriv (deriv (density μ)) y / density μ y - sc μ y^2 := by
  have hs (x : ℝ) : sc μ x = deriv (density μ) x / density μ x := by
    rw [(dens_D μ x).deriv]
    have hp := density_pos μ x
    field_simp
  refine ⟨hs y,?_⟩
  have hd := ((second_deriv μ y).differentiableAt.hasDerivAt).fun_div
    ((first_deriv μ y).differentiableAt.hasDerivAt) (density_pos μ y).ne'
  rw [show sc μ = fun x => deriv (density μ) x / density μ x from funext hs,hd.deriv]
  have hp := density_pos μ y
  field_simp
end
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentAction.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Outer

def hinge (t x : ℝ) := max (x-t) 0

theorem hinge_int (p : Parameters) (t : ℝ) : Integrable (hinge t) p.source :=
  ((raw_int p).sub (integrable_const _)).sup (integrable_const _)

theorem hinge_value (hp : p.σ=5) (h : a ≤ t) :
    (∫ x in Ioi a, hinge t x ∂p.source) = excess p t*Geo.tail p t := by
  have hh : hinge t = (Ioi t).indicator (fun x => x-t) := by
    ext x
    rcases le_or_gt x t with he|he
    · have hn : x ∉ Ioi t := not_lt.mpr he
      rw [hinge,max_eq_right (sub_nonpos.mpr he),indicator_of_notMem hn]
    rw [hinge,max_eq_left (sub_nonneg.mpr he.le),indicator_of_mem (mem_Ioi.mpr he)]
  rw [hh,setIntegral_indicator measurableSet_Ioi,inter_eq_self_of_subset_right
    (Ioi_subset_Ioi h),excess_int hp]

theorem force_trial (ht : Remote.Policy p T h) (hk : p.k^2=0.04) (hu : R h u ≤ 0.24)
    (hx : u ≤ x) :
    T x-u ≤ x-u+Real.sqrt ((x-u)^2+6) ∧
      x-u+Real.sqrt ((x-u)^2+6) ≤ 2*(x-u)+Real.sqrt 6 := by
  have hh := ht.opt x u
  rw [hk,row,row] at hh
  have hn : 0 ≤ R h (T x) := integral_nonneg (fun _ => sq_nonneg _)
  have h1 : T x-x ≤ Real.sqrt ((x-u)^2+6) := by
    exact le_trans (le_abs_self _) ((Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
      (by rw [sq_abs]; linarith only [hh,hn,hu]))
  have h2 : Real.sqrt ((x-u)^2+6) ≤ x-u+Real.sqrt 6 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨add_nonneg (sub_nonneg.mpr hx) (Real.sqrt_nonneg _),by linarith only [mul_nonneg (sub_nonneg.mpr hx) (Real.sqrt_nonneg 6),Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)]⟩
  constructor <;> linarith only [h1,h2]

theorem force_point (ht : Remote.Policy p T h) (hk : p.k^2=0.04)
    (hu : R h (a+D) ≤ 0.24)
    (hin : ∀ x, a < x → x ≤ a+D → T x-(a+D) ≤ 0.093*(x-a))
    (hx : a < x) :
    T x-a ≤ D+Real.sqrt 6 + 0.093*(x-a) + 2*hinge (a+D) x := by
  rcases le_total x (a+D) with he|he
  · linarith only [hin x hx he,Real.sqrt_nonneg 6,show 0 ≤ hinge (a+D) x from le_max_right _ _]
  have hh := force_trial ht hk hu he
  rw [hinge,max_eq_left (sub_nonneg.mpr he)]
  linarith only [hh.1,hh.2,hx]

theorem ratio_window (p : Parameters) (ha : a ≤ b) :
    0 < nextRatio p a b ∧ nextRatio p a b ≤ 1 := by
  have hi : Geo.tail p b ≤ Geo.tail p a := measureReal_mono (Ioi_subset_Ioi ha)
  exact ⟨div_pos (Geo.tpos _ _) (Geo.tpos _ _),(div_le_one (Geo.tpos _ _)).mpr hi⟩

theorem action_upper (hp : p.σ=5) (ht : Remote.Policy p T h) (hk : p.k^2=0.04)
    (hd : 0 ≤ D) (hu : R h (a+D) ≤ 0.24)
    (hin : ∀ x, a < x → x ≤ a+D → T x-(a+D) ≤ 0.093*(x-a)) :
    extension p T a a ≤ D+Real.sqrt 6+0.093*excess p a+
      2*excess p (a+D)*nextRatio p a (a+D) := by
  have hi : IntegrableOn (fun x => 0.093*(x-a)) (Ioi a) p.source :=
    ((raw_int p).sub (integrable_const _)).integrableOn.const_mul _
  have hj : IntegrableOn (fun x => D+Real.sqrt 6+0.093*(x-a)) (Ioi a) p.source :=
    (integrable_const _).add hi
  have hh : (∫ x in Ioi a, T x-a ∂p.source) ≤
      (∫ x in Ioi a, D+Real.sqrt 6+0.093*(x-a)+2*hinge (a+D) x ∂p.source) := by
    apply setIntegral_mono_on ((integrable_policy ht).integrableOn.sub (integrable_const _))
      (hj.add ((hinge_int _ _).integrableOn.const_mul _)) measurableSet_Ioi
    exact fun _ hx => force_point ht hk hu hin hx
  rw [extension_int,integral_add hj ((hinge_int _ _).integrableOn.const_mul _),
    integral_add (integrable_const _) hi,integral_const_mul,integral_const_mul,excess_int hp,
    hinge_value hp (by linarith),setIntegral_const,smul_eq_mul,
    show p.source.real (Ioi a)=Geo.tail p a by rfl] at hh
  apply le_of_mul_le_mul_right _ (Geo.tpos p a)
  rw [add_mul,nextRatio,mul_assoc (2*_),div_mul_cancel₀ _ (Geo.tpos p a).ne']
  linarith only [hh]
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentNegative.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open TableBound

theorem bottleneck (hr0 : 0 ≤ r) (hD : D ≤ x+s) (hr : 1 ≤ r*(D-r)) (h : x*s < 1) : min x s < r := by
  by_contra! hn
  have ht := le_min_iff.mp hn
  linarith only [hr,h,mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2),
    mul_nonneg hr0 (sub_nonneg.mpr hD)]

theorem negative_poly (hs : 0 ≤ x+s) (h : x*s ≤ 1) :
    |poly x s| ≤ (x+s)*(1+(max x s)^2) := by
  have hm : 0 ≤ max x s := by linarith only [hs,le_max_left x s,le_max_right x s]
  rw [poly,abs_mul,abs_of_nonneg hs,abs_of_nonpos (sub_nonpos.mpr h)]
  apply mul_le_mul_of_nonneg_left _ hs
  rcases le_total x s with he|he
  · rw [max_eq_right he] at *
    linarith only [mul_nonneg hs hm]
  rw [max_eq_left he] at *
  linarith only [mul_nonneg hs hm]

theorem negative_local (hj : 4.2 ≤ x+s) (hl : G-1 ≤ x+s) (hu : x+s ≤ G+1)
    (h : x*s < 1) :
    min x s < 0.26 ∧ G-1.26 ≤ max x s ∧ |poly x s| ≤ (G+1)*(1+(max x s)^2) := by
  have hh := bottleneck (by norm_num) hj (r:=0.26) (by norm_num) h
  refine ⟨hh,by linarith only [hh,hl,min_add_max x s],?_⟩
  exact (negative_poly (by linarith) h.le).trans
    (mul_le_mul_of_nonneg_right hu (by positivity))

theorem negative_remote (hd : 8.4 ≤ D) (hj : D ≤ x+s) (h : x*s < 1) :
    min x s < 0.131 ∧ D-0.131 < max x s ∧ |poly x s| ≤ 2*max x s*(1+(max x s)^2) := by
  have hh := bottleneck (by norm_num) hj (r:=0.131) (by linarith) h
  refine ⟨hh,by linarith only [hh,hj,min_add_max x s],?_⟩
  exact (negative_poly (by linarith) h.le).trans
    (mul_le_mul_of_nonneg_right (by linarith only [le_max_left x s,le_max_right x s]) (by positivity))

theorem negative_tail (hc : 0 < c) :
    (∫ x in Ici c, 1+x^2 ∂noise) ≤ (c+2/c)*bell c := by
  have hq : c*noise.real (Ici c) ≤ bell c := by
    rw [← moment_tail, mul_comm, ← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on (integrable_const _) Remote.centered_noise.1.integrableOn
      measurableSet_Ici (fun _ hx => hx)
  have hh := Resolution.tail_two c
  rw [integral_sub (noise_int 2).integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul] at hh
  rw [integral_add (integrable_const _) (noise_int 2).integrableOn,setIntegral_const,smul_eq_mul]
  have hb : noise.real (Ici c) ≤ bell c/c := (le_div_iff₀ hc).mpr ((mul_comm ..).le.trans hq)
  rw [add_mul,show 2/c*bell c=2*(bell c/c) by ring]
  linarith only [hh,hb]

theorem negative_remote_tail (c : ℝ) :
    (∫ x in Ici c, 2*x*(1+x^2) ∂noise)/0.08 = 25*(c^2+3)*bell c := by
  rw [show (fun x : ℝ => 2*x*(1+x^2))=(fun x => 2*(x+x^3)) by ext x;ring,
    integral_const_mul,integral_add Remote.centered_noise.1.integrableOn (noise_int 3).integrableOn,
    moment_tail,V11.RMS.tail_three]
  ring
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentTerminal.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

section
open Outer Outer.Debit

def reach (D : ℝ) := min 4.7 (D+1.2)
def terminalOffset (D x : ℝ) := 0.074*x+0.126*max (x-D) 0
def terminalRate : ℝ := 37.3/25

theorem range_end (hp : a ∈ Icc (31.59:ℝ) 32.36) (hc : 5.8 < c-a) :
    37.3 < c := by linarith only [hp.1,hc]

theorem terminal_checks (hx : x ∈ Icc (0:ℝ) 1.2) (hu : V ≤ 0.22) :
    V+0.04*x^2 ≤ 0.22+0.04*1.2^2 ∧
    (0.22:ℝ)+0.04*1.2^2 < 0.35 ∧
    (0.22:ℝ)+0.04*1.2^2 < 0.036*(4-1.2)^2 ∧
    (0.22:ℝ)+0.04*1.2^2 < 0.16+0.033*(3.55-1.2)^2 := by
  exact ⟨add_le_add hu (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 2)
    (by norm_num)),by norm_num,by norm_num,by norm_num⟩

theorem terminal_span (hd : 2.5 ≤ D) :
    2.5 < reach D ∧ reach D ≤ 4.7 ∧ max (reach D-D) 0 ≤ 1.2 := by
  have hh : reach D ≤ D+1.2 := min_le_right ..
  exact ⟨lt_min (by norm_num) (by linarith),min_le_left ..,max_le (by linarith) (by norm_num)⟩

theorem terminal_point (hd : 2.5 ≤ D) (hx : x ∈ Icc 0 (reach D))
    (he : c+D ≤ a) (hl : T (c+x) ≥ c+D)
    (hin : c+x ≤ a → T (c+x) ≤ c+D+0.074*x)
    (ha : a ≤ c+x → a-(c+D) ≤ 0.074*(a-c))
    (hout : ∀ y ∈ Icc (0:ℝ) 1.2, T (a+y)-a ≤ 0.20*y) :
    0 ≤ T (c+x)-(c+D) ∧ T (c+x)-(c+D) ≤ terminalOffset D x ∧
      terminalOffset D x ≤ 0.499 ∧ terminalOffset D x ≤ terminalOffset 2.5 x := by
  obtain ⟨_,ht,hv⟩ := terminal_span hd
  have h1 : max (x-D) 0 ≤ 1.2 := (max_le_max (sub_le_sub_right hx.2 _) le_rfl).trans hv
  have h2 : x-D ≤ max (x-D) 0 := le_max_left ..
  have h3 : 0 ≤ max (x-D) 0 := le_max_right ..
  unfold terminalOffset
  refine ⟨sub_nonneg.mpr hl,?_,by linarith only [h1,hx.2,ht],?_⟩
  · rcases le_total (c+x) a with h|h
    · linarith only [hin h,h3]
    have hh := hout (c+x-a) ⟨sub_nonneg.mpr h,by linarith only [h1,h2,he]⟩
    rw [add_sub_cancel] at hh
    linarith only [hh,ha h,he,h2]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_left hd _) le_rfl)
    (by norm_num))

theorem terminal_shift (hp : p.σ=5) (hc : 37.3 ≤ c) (ht : 0 ≤ t) (b : ℝ) :
    Source.mass p (c+t) b ≤ exp (-t*terminalRate)*Source.mass p c b := by
  have hr : Source.mass p c (b-t) ≤ Source.mass p c b :=
    measureReal_mono (Ioc_subset_Ioc le_rfl (sub_le_self _ ht))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le)
  have hh := Geo.bslide p t c (b-t)
  rw [add_sub_cancel,add_comm t c] at hh
  rw [Source.mass,Source.mass,hh]
  rw [show p.source.real (Ioc c (b-t)) = ∫ x in Ioc c (b-t), dens p (0+x) by
    simpa only [zero_add] using Geo.bslide p 0 c (b-t),← integral_const_mul]
  apply setIntegral_mono_on (Geo.density_int p t).integrableOn
    ((Geo.density_int p 0).integrableOn.const_mul _) measurableSet_Ioc
  intro x hx
  rw [zero_add,add_comm t x,Geo.shift_density hp,mul_comm (dens p x)]
  apply mul_le_mul_of_nonneg_right _ (gaussianPDFReal_nonneg ..)
  rw [Real.exp_le_exp,terminalRate]
  linarith only [mul_le_mul_of_nonneg_left (hc.trans hx.1.le) ht,sq_nonneg t]

def terminalBudget :=
  0.074^2*(2/terminalRate^2)+exp (-2.5*terminalRate)*
    (2*0.074*0.126*(2/terminalRate^2+2.5/terminalRate)+0.126^2*(2/terminalRate^2))

theorem terminal_budget : terminalBudget < 0.007 := by
  have ht : exp (-2.5*terminalRate) ≤ 0.03 := by
    have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (show 2.718 ≤ exp 1 by linarith [Real.exp_one_gt_d9]) 4
    rw [← Real.exp_nat_mul] at h₁
    have h₂ := mul_le_mul h₁ (Real.add_one_le_exp (-0.27)) (by norm_num) (Real.exp_pos _).le
    rw [← Real.exp_add] at h₂
    rw [show (-2.5:ℝ)*terminalRate= -3.73 by norm_num [terminalRate],Real.exp_neg,
      ←one_div,div_le_iff₀ (Real.exp_pos _)]
    norm_num at h₂
    linarith only [h₂]
  unfold terminalBudget
  refine lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (by norm_num [terminalRate]))) ?_
  norm_num [terminalRate]
end

section
open Outer Outer.Debit

theorem kept_moments (hp : p.σ=5) (hc : 37.3 ≤ c) (hb : c < b) :
    (∫ x in Ioc c b, x-c ∂p.source) ≤ (1/terminalRate)*Source.mass p c b ∧
    (∫ x in Ioc c b, (x-c)^2 ∂p.source) ≤ (2/terminalRate^2)*Source.mass p c b := by
  have h0 : 0 < c := by linarith
  have hm : Source.mean p c b ≤ 1/terminalRate := by
    refine (Source.range hp h0 hb).trans ?_
    rw [div_le_div_iff₀ h0 (by norm_num [terminalRate]),terminalRate]
    linarith
  have hs := pow_le_pow_left₀ (Source.mean_nonneg p hb) hm 2
  have ht := (Source.second_moment hp h0 hb).trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  rw [div_pow,one_pow,← mul_div_assoc,mul_one] at ht
  rw [(Source.normalized p hb).1,(Source.normalized p hb).2]
  exact ⟨mul_le_mul_of_nonneg_right hm (Source.pos p hb).le,
    mul_le_mul_of_nonneg_right ht (Source.pos p hb).le⟩

def farExtra (a x : ℝ) :=
  2*0.074*0.126*((x-a)^2+2.5*(x-a))+0.126^2*(x-a)^2

theorem extra_moment (hp : p.σ=5) (hc : 37.3 ≤ c) (hb : c+2.5 < b) :
    (∫ x in Ioc (c+2.5) b, farExtra (c+2.5) x ∂p.source) ≤
    exp (-2.5*terminalRate)*
      (2*0.074*0.126*(2/terminalRate^2+2.5/terminalRate)+0.126^2*(2/terminalRate^2))*
        Source.mass p c b := by
  have hi := Source.sample p (c+2.5) b
  have hj := excess_integrable p (c+2.5) b
  obtain ⟨hh,hk⟩ := kept_moments hp (by linarith) hb
  have ht := terminal_shift hp hc (show (0:ℝ) ≤ 2.5 by norm_num) b
  have hu := mul_le_mul_of_nonneg_left ht (show 0 ≤ 1/terminalRate by norm_num [terminalRate])
  have hv := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2/terminalRate^2 by norm_num [terminalRate])
  have hL : IntegrableOn (fun x => (x-(c+2.5))^2+2.5*(x-(c+2.5))) (Ioc (c+2.5) b) p.source := hi.add (hj.const_mul _)
  unfold farExtra
  rw [integral_add (hL.const_mul _) (hi.const_mul _),integral_const_mul,
    integral_const_mul,integral_add hi (hj.const_mul 2.5),integral_const_mul]
  norm_num [terminalRate] at hh hk hu hv ⊢
  linarith only [hh,hk,hu,hv]

theorem offset_split (c x : ℝ) :
    terminalOffset 2.5 (x-c)^2 =
    0.074^2*(x-c)^2+(Ioi (c+2.5)).indicator (farExtra (c+2.5)) x := by
  rcases le_or_gt x (c+2.5) with hx|hx
  · rw [terminalOffset,max_eq_right (by linarith : x-c-2.5 ≤ 0),
      indicator_of_notMem (show x ∉ Ioi (c+2.5) from not_lt.mpr hx)]
    ring
  rw [terminalOffset,max_eq_left (by linarith : 0 ≤ x-c-2.5),
    indicator_of_mem (mem_Ioi.mpr hx),farExtra]
  ring

theorem terminal_cost (hp : p.σ=5) (hc : 37.3 ≤ c) (hb : c+2.5 < b) :
    (∫ x in Ioc c b, terminalOffset 2.5 (x-c)^2 ∂p.source) <
      0.007*Source.mass p c b := by
  have hh : c < b := by linarith
  have hi := Source.sample p c b
  have hj := (array_int p (a:=c) (b:=b) (f:=farExtra (c+2.5)) (by unfold farExtra;fun_prop)).1
  simp_rw [offset_split]
  rw [integral_add (hi.const_mul _) (hj.indicator measurableSet_Ioi),
    integral_const_mul,setIntegral_indicator measurableSet_Ioi,
    show Ioc c b ∩ Ioi (c+2.5) = Ioc (c+2.5) b by
      ext x;simp only [mem_inter_iff,mem_Ioc,mem_Ioi]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨by linarith [h.1],h.2⟩,h.1⟩⟩]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right terminal_budget (Source.pos p hh))
  unfold terminalBudget
  linarith only [(kept_moments hp hc hh).2, extra_moment hp hc hb]
end

section
open Outer Outer.Debit Outer.Debit.Late

theorem centered_integrable (ht : Remote.Policy p T h) (u : ℝ) :
    Integrable (fun x => (T x-u)^2) p.source := by
  simp_rw [sub_sq]
  exact ((signal_moment p.source_moment.1 ht.adm).1.sub
    (((integrable_policy ht).const_mul _).mul_const _)) |>.add (integrable_const _)

theorem centered_le (ht : Remote.Policy p T h) (hc : c < b) (u : ℝ) :
    (∫ x in Ioc c b, fluctuation p T c b x^2 ∂p.source) ≤
      ∫ x in Ioc c b, (T x-u)^2 ∂p.source := by
  let m := intervalMean p T c b
  have he : (∫ x in Ioc c b, T x ∂p.source) = m*Source.mass p c b :=
    (div_mul_cancel₀ _ (interval_mass_pos p hc).ne').symm
  have hh (v : ℝ) : (∫ x in Ioc c b, (T x-v)^2 ∂p.source) =
      (∫ x in Ioc c b, T x^2 ∂p.source)-2*v*(m*Source.mass p c b)+v^2*Source.mass p c b := by
    have hi := (signal_moment p.source_moment.1 ht.adm).1.integrableOn (s:=Ioc c b)
    have hj := (((integrable_policy ht).integrableOn (s:=Ioc c b)).const_mul 2).mul_const v
    have ht' : IntegrableOn (fun x => T x^2-2*T x*v) (Ioc c b) p.source := hi.sub hj
    simp_rw [sub_sq]
    rw [integral_add ht' (integrable_const _),integral_sub hi hj,
      integral_mul_const,integral_const_mul,he,setIntegral_const,smul_eq_mul,Source.mass]
    ring
  change (∫ x in Ioc c b, (T x-m)^2 ∂p.source) ≤ _
  rw [hh,hh]
  linarith only [mul_nonneg (sq_nonneg (m-u)) (Source.pos p hc).le]

theorem terminal_variance (hp : p.σ=5) (hc : 37.3 ≤ c) (hd : 2.5 ≤ D)
    (ht : Remote.Policy p T h)
    (hl : ∀ x ∈ Ioc c (c+reach D), T x-(c+D) ∈ Icc 0 (terminalOffset D (x-c))) :
    signalVar p T c (c+reach D) < 0.007 := by
  have hb : c+2.5 < c+reach D := by linarith only [(terminal_span hd).1]
  have hh : c < c+reach D := by linarith
  rw [signalVar,div_lt_iff₀ (Source.pos p hh)]
  refine lt_of_le_of_lt ((centered_le ht hh (c+D)).trans ?_) (terminal_cost hp hc hb)
  have hi := array_int p (a:=c) (b:=c+reach D) (f:=fun x => terminalOffset 2.5 (x-c))
    (by unfold terminalOffset;fun_prop)
  apply setIntegral_mono_on (centered_integrable ht _).integrableOn hi.2 measurableSet_Ioc
  intro x hx
  have hm : terminalOffset D (x-c) ≤ terminalOffset 2.5 (x-c) := by
    unfold terminalOffset
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (max_le_max (sub_le_sub_left hd _) le_rfl) (by norm_num))
  exact pow_le_pow_left₀ (hl x hx).1 ((hl x hx).2.trans hm) 2
end

section
open Outer Outer.Debit

theorem truncated_mean (hab : a < b) (hi : Integrable f p.source) (hf : Monotone f) :
    intervalMean p f a b ≤ extension p f a 0 := by
  have he : intervalMean p f a b ≤ f b := by
    rw [intervalMean,div_le_iff₀ (interval_mass_pos p hab),mul_comm,←smul_eq_mul,←setIntegral_const]
    exact setIntegral_mono_on hi.integrableOn (integrable_const _) measurableSet_Ioc
      fun _ hx => hf hx.2
  have ht : 0 ≤ extension p f b (intervalMean p f a b) := by
    rw [extension,Geo.conditional_formula]
    exact div_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ hx =>
      sub_nonneg.mpr (he.trans (hf hx.le))) (Geo.tpos _ _).le
  rw [extension_split hi hab,sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg (ratio_window p hab.le).1.le ht)

def meanSlack (p : Parameters) (c D : ℝ) :=
  0.074*(25/c)+0.20*(25/c)*nextRatio p c (c+D)

theorem terminal_mean (hp : p.σ=5) (hc : 37.3 ≤ c) (hd : 2.5 ≤ D)
    (ht : Remote.Policy p T h) (hb : c < b)
    (hl : ∀ x ∈ Ioc c b, T x-(c+D) ∈ Icc 0 (terminalOffset D (x-c))) :
    intervalMean p T c b-(c+D) ∈ Icc 0 (meanSlack p c D) := by
  let f := fun x => 0.074*(x-c)+0.20*hinge (c+D) x
  have hi : Integrable f p.source :=
    (((raw_int p).sub (integrable_const _)).const_mul _).add ((hinge_int _ _).const_mul _)
  have hm : Monotone f := by
    intro x y hxy
    exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy _) (by norm_num))
      (mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right hxy _) le_rfl) (by norm_num))
  have he : intervalMean p T c b-(c+D) = (∫ x in Ioc c b, T x-(c+D) ∂p.source)/Source.mass p c b := by
    rw [integral_sub (integrable_policy ht).integrableOn (integrable_const _),
      setIntegral_const,smul_eq_mul,intervalMean,Source.mass,sub_div,mul_comm (p.source.real _),
      mul_div_cancel_right₀ _ (interval_mass_pos p hb).ne']
  rw [he]
  refine ⟨div_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ hx => (hl _ hx).1)
    (Source.pos p hb).le,?_⟩
  refine le_trans (b:=intervalMean p f c b) ?_ ((truncated_mean hb hi hm).trans ?_)
  · apply div_le_div_of_nonneg_right _ (Source.pos p hb).le
    apply setIntegral_mono_on ((integrable_policy ht).integrableOn.sub (integrable_const _))
      hi.integrableOn measurableSet_Ioc
    intro x hx
    refine (hl x hx).2.trans ?_
    unfold terminalOffset f hinge
    rw [show x-c-D=x-(c+D) by ring]
    linarith only [le_max_right (x-(c+D)) 0]
  have hh : extension p f c 0 =
      0.074*excess p c+0.20*excess p (c+D)*nextRatio p c (c+D) := by
    have hj : IntegrableOn (fun x => x-c) (Ioi c) p.source :=
      (raw_int p).integrableOn.sub (integrable_const _)
    rw [extension,Geo.conditional_formula]
    simp only [sub_zero]
    unfold f
    rw [integral_add (hj.const_mul _) ((hinge_int _ _).integrableOn.const_mul _),
      integral_const_mul,integral_const_mul,excess_int hp,hinge_value hp (by linarith),nextRatio]
    field_simp [(Geo.tpos p c).ne']
  have h0 := excess_upper hp (show 0 < c by linarith)
  have h1 := (excess_mono hp (show c ≤ c+D by linarith)).trans h0
  rw [hh,meanSlack]
  exact add_le_add (mul_le_mul_of_nonneg_left h0 (by norm_num))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num))
      (ratio_window p (by linarith)).1.le)

theorem terminal_trial (ht : Remote.Policy p T h) (hk : p.k^2=0.04) (hu : R h u ≤ 0.24)
    (x : ℝ) : T x-u ≤ 2*hinge u x+Real.sqrt 6 := by
  rcases le_total u x with he|he
  · have hh := force_trial ht hk hu he
    rw [hinge,max_eq_left (sub_nonneg.mpr he)]
    exact hh.1.trans hh.2
  rw [hinge,max_eq_right (sub_nonpos.mpr he),mul_zero,zero_add]
  have hh := ht.opt x u
  rw [hk,row,row] at hh
  have hn : 0 ≤ R h (T x) := integral_nonneg (fun _ => sq_nonneg _)
  by_cases hm : T x ≤ u
  · exact (sub_nonpos.mpr hm).trans (Real.sqrt_nonneg _)
  have hk' := mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr (le_of_not_ge hm))
  exact Real.le_sqrt_of_sq_le (by linarith only [hh,hn,hu,hk'])
end

section
open Outer Outer.Debit

theorem terminal_extension (hp : p.σ=5) (hc : 37.3 ≤ c) (hd : 2.5 ≤ D)
    (ht : Remote.Policy p T h) (hk : p.k^2=0.04) (hu : R h (c+D) ≤ 0.24)
    (hm : c+D ≤ m) :
    extension p T (c+reach D) m ≤ 2*(25/c)+2.4+2.45 := by
  let b := c+reach D
  have hb : c ≤ b := by unfold b;linarith only [(terminal_span hd).1]
  have hi : IntegrableOn (fun x => x-b) (Ioi b) p.source :=
    (raw_int p).integrableOn.sub (integrable_const _)
  have he : (∫ x in Ioi b, T x-m ∂p.source) ≤
      (∫ x in Ioi b, 2*(x-b)+(2.4+2.45) ∂p.source) := by
    apply setIntegral_mono_on ((integrable_policy ht).integrableOn.sub (integrable_const _))
      ((hi.const_mul _).add (integrable_const _)) measurableSet_Ioi
    intro x hx
    have hh : hinge (c+D) x ≤ x-b+1.2 := by
      have h1 := (terminal_span hd).2.2
      have h2 : reach D-D ≤ max (reach D-D) 0 := le_max_left ..
      apply max_le
      · unfold b;linarith only [h1,h2]
      exact add_nonneg (sub_nonneg.mpr (mem_Ioi.mp hx).le) (by norm_num)
    have hr : Real.sqrt 6 ≤ 2.45 := (Real.sqrt_le_iff).mpr (by norm_num)
    change T x-m ≤ 2*(x-b)+(2.4+2.45)
    linarith only [terminal_trial ht hk hu x,hh,hm,hr]
  rw [extension_int,integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,
    excess_int hp,setIntegral_const,smul_eq_mul,show p.source.real (Ioi b)=Geo.tail p b by rfl] at he
  have ht' := (excess_mono hp hb).trans (excess_upper hp (by linarith : 0 < c))
  apply le_of_mul_le_mul_right _ (Geo.tpos p b)
  change extension p T b m*Geo.tail p b ≤ _
  linarith only [he,mul_le_mul_of_nonneg_right ht' (Geo.tpos p b).le]

theorem terminal_force (hp : p.σ=5) (hc : 37.3 ≤ c) (hd : 2.5 ≤ D)
    (ht : Remote.Policy p T h) (hk : p.k^2=0.04) (hu : R h (c+D) ≤ 0.24)
    (hl : ∀ x ∈ Ioc c (c+reach D), T x-(c+D) ∈ Icc 0 (terminalOffset D (x-c))) :
    averageForce p T c ≤ D-excess p c+meanSlack p c D+
      nextRatio p c (c+reach D)*(2*(25/c)+2.4+2.45) := by
  have hb : c < c+reach D := by linarith only [(terminal_span hd).1]
  have hm := terminal_mean hp hc hd ht hb hl
  have hh := terminal_extension hp hc hd ht hk hu (sub_nonneg.mp hm.1)
  rw [source_formula hp ht hb]
  exact add_le_add (by linarith only [hm.2]) (mul_le_mul_of_nonneg_left hh (ratio_window p hb.le).1.le)
end

section
def oddsFloor (d b z : ℝ) := 0.99449*b*exp (d*z-d^2/2)
def terminalFloor (d b z : ℝ) := (d-0.5)*oddsFloor d b z/(1+oddsFloor d b z)

theorem trace_floor_size (hd : 0.5 ≤ d) (hb : 0 ≤ b) (z : ℝ) :
    0 ≤ oddsFloor d b z ∧ 0 ≤ terminalFloor d b z ∧ terminalFloor d b z ≤ d-0.5 ∧
    (d-0.5-terminalFloor d b z)*oddsFloor d b z=terminalFloor d b z := by
  have hp : 0 ≤ oddsFloor d b z := by unfold oddsFloor;positivity
  have hu := sub_nonneg.mpr hd
  unfold terminalFloor
  refine ⟨hp,by positivity,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  field_simp
  ring_nf

theorem trace_one (hw : 0 ≤ w) (hh : 0 ≤ H) (hz : 1 ≤ z*H) :
    (w+H)*exp (-z*w-w^2/2) ≤ H := by
  rw [show -z*w-w^2/2= -(z*w+w^2/2) by ring,Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z*w+w^2/2)) hh,
    mul_le_mul_of_nonneg_left hz hw,mul_nonneg hh (sq_nonneg w)]

theorem trace_upper (hw : u ≤ w) (hh : 0 ≤ H) (hz : 1 ≤ z*H) :
    (w-u+H)*Gaussian.W (u-z) w ≤ H*Gaussian.W (u-z) u := by
  have he : Gaussian.W (u-z) w =
      exp (-z*(w-u)-(w-u)^2/2)*Gaussian.W (u-z) u := by
    unfold Gaussian.W
    rw [← Real.exp_add]
    ring_nf
  rw [he,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (trace_one (sub_nonneg.mpr hw) hh hz) (Wpos _ _).le

variable {ρ ξ : Measure ℝ} [IsFiniteMeasure ρ] [IsFiniteMeasure ξ]

omit [IsFiniteMeasure ρ] in
theorem trace_mass (hs : ρ ≤ μ) (hq : 0 ≤ q) (hb : 0 ≤ b) (hn : Narrow ν 0.011)
    (ht : ENNReal.ofReal (b*q) • ν.map (fun v => u-d+v) ≤ ρ) (z : ℝ) :
    oddsFloor d b z*q*Gaussian.W (u-z) u ≤ ∫ w, Gaussian.W (u-z) w ∂ρ := by
  have hr := (Zint μ (u-z)).mono_measure hs
  refine le_trans ?_ (integral_mono_measure ht (.of_forall fun w => (Wpos _ _).le) hr)
  rw [integral_smul_measure,ENNReal.toReal_ofReal (mul_nonneg hb hq),smul_eq_mul,
    integral_map (show Measurable (fun v => u-d+v) by fun_prop).aemeasurable
      (Wcont (u-z)).aestronglyMeasurable]
  have he (v : ℝ) : Gaussian.W (u-z) (u-d+v) =
      (Gaussian.W (u-z) u*exp (d*z-d^2/2))*exp (v*(d-z)-v^2/2) := by
    unfold Gaussian.W
    rw [←Real.exp_add,←Real.exp_add]
    ring_nf
  simp_rw [he]
  rw [integral_const_mul,← ratioF]
  have hk : 0.99449 ≤ ratioF ν (d-z) := by linarith only [hn.lower (d-z)]
  unfold oddsFloor
  linarith only [mul_le_mul_of_nonneg_left hk (mul_nonneg (mul_nonneg hb hq)
    (mul_pos (Wpos (u-z) u) (Real.exp_pos (d*z-d^2/2))).le)]

omit [IsFiniteMeasure ρ] in
theorem trace_posterior (hs : μ = ρ+ξ) (hd : 0.5 ≤ d) (hb : 0 ≤ b)
    (hl : ∀ᵐ w ∂ρ, w ≤ u-(d-0.5)) (hr : ∀ᵐ w ∂ξ, u ≤ w)
    (hm : oddsFloor d b z*ξ.real univ*Gaussian.W (u-z) u ≤ ∫ w, Gaussian.W (u-z) w ∂ρ)
    (hz : 1 ≤ z*terminalFloor d b z) : terminalFloor d b z ≤ u-post μ (u-z) := by
  let H := terminalFloor d b z
  let y := u-z
  let F := fun w => (w-u+H)*Gaussian.W y w
  have hρ : ρ ≤ μ := by rw [hs];exact le_add_of_nonneg_right bot_le
  have hξ : ξ ≤ μ := by rw [hs];exact le_add_of_nonneg_left bot_le
  obtain ⟨_,h0,h1,h2⟩ := trace_floor_size hd hb z
  have hc : 0 ≤ d-0.5-H := sub_nonneg.mpr h1
  have hj : F = fun w => w*Gaussian.W y w-(u-H)*Gaussian.W y w := by
    ext w;unfold F;ring
  have hi : Integrable F μ := by
    rw [hj]
    exact (Mint _ _).sub ((Zint _ _).const_mul _)
  have ha : (∫ w, F w ∂ρ) ≤ -(d-0.5-H)*(∫ w, Gaussian.W y w ∂ρ) := by
    rw [←integral_const_mul]
    apply integral_mono_ae (hi.mono_measure hρ) (((Zint μ y).mono_measure hρ).const_mul _)
    filter_upwards [hl] with w hw
    exact mul_le_mul_of_nonneg_right (by linarith only [hw]) (Wpos _ _).le
  have hb' : (∫ w, F w ∂ξ) ≤ ξ.real univ*(H*Gaussian.W y u) := by
    rw [←smul_eq_mul,←integral_const]
    apply integral_mono_ae (hi.mono_measure hξ) (integrable_const _)
    filter_upwards [hr] with w hw using trace_upper hw h0 hz
  have he : (∫ w, F w ∂μ) ≤ 0 := by
    rw [hs,integral_add_measure (hi.mono_measure hρ) (hi.mono_measure hξ)]
    change (d-0.5-H)*oddsFloor d b z=H at h2
    change oddsFloor d b z*ξ.real univ*Gaussian.W y u ≤ _ at hm
    linarith only [ha,hb',mul_le_mul_of_nonneg_left hm hc,
      congrArg (fun t => t*ξ.real univ*Gaussian.W y u) h2]
  rw [hj,integral_sub (Mint _ _) ((Zint _ _).const_mul _),integral_const_mul,
    ← Gaussian.M,← Z] at he
  change H ≤ u-Gaussian.M μ y/Z μ y
  rw [le_sub_comm,div_le_iff₀ (Zpos _ _)]
  linarith only [he]
end

section
variable {ρ ξ : Measure ℝ} [IsFiniteMeasure ρ] [IsFiniteMeasure ξ]

omit [IsFiniteMeasure ρ] in
theorem terminal_risk (hs : μ = ρ+ξ) (hd : 0.5 ≤ d) (hb : 0 ≤ b)
    (hl : ∀ᵐ w ∂ρ, w ≤ u-(d-0.5)) (hr : ∀ᵐ w ∂ξ, u ≤ w)
    (hm : ∀ z, oddsFloor d b z*ξ.real univ*Gaussian.W (u-z) u ≤ ∫ w, Gaussian.W (u-z) w ∂ρ)
    (hi : Integrable (fun t => t^2) μ) :
    (∫ z in {z | 0 < z ∧ 1 ≤ z*terminalFloor d b z}, terminalFloor d b z^2 ∂noise) ≤
      R (post μ) u := by
  let S := {z | 0 < z ∧ 1 ≤ z*terminalFloor d b z}
  have hS : MeasurableSet S := by
    have hf : Measurable (terminalFloor d b) := by unfold terminalFloor oddsFloor;fun_prop
    exact measurableSet_Ioi.inter (measurableSet_le measurable_const (measurable_id.mul hf))
  let F := fun z => (u-post μ (u+z))^2
  have hj : Integrable F noise := R_integrable (post_cont _) (Real.sqrt_nonneg _) (post_growth hi) _
  have hF : Measurable F := by
    have hc := (post_cont μ).measurable
    unfold F;fun_prop
  obtain ⟨hk,he⟩ := V11.RMS.mirror hF hj
  change _ ≤ ∫ z, F z ∂noise
  rw [← he]
  refine le_trans ?_ (setIntegral_le_integral (s:=S) hk (.of_forall fun z => sq_nonneg _))
  apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hk.integrableOn
  filter_upwards [ae_restrict_mem hS] with z hz
  exact pow_le_pow_left₀ (trace_floor_size hd hb z).2.1
    (by simpa only [sub_eq_add_neg] using trace_posterior hs hd hb hl hr (hm z) hz.2) 2

theorem terminal_near_loss (hj : 4.2 ≤ x+s) (hg : G-0.5 ≤ x+s) (h : x*s < 1) :
    max 4.2 (G-0.5)-0.261 < max x s := by
  have hh := bottleneck (by norm_num) hj (r:=0.261) (by norm_num) h
  linarith only [hh,max_le hj hg,min_add_max x s]

theorem terminal_far_loss (hj : 8.4 ≤ x+s) (hg : G+P-1 ≤ x+s) (h : x*s < 1) :
    G+P-1-0.14 < max x s := by
  have hh := negative_remote (D:=8.4) le_rfl hj h
  linarith only [hg,hh.1,min_add_max x s]
end
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentDominance.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def clampFun (f : ℝ → ℝ) (a b x : ℝ) := f (max a (min x b))
theorem clamp_continuous (hc : ContinuousOn f (Icc a b)) (h : a ≤ b) :
    Continuous (clampFun f a b) :=
  hc.comp_continuous (f:=fun x => max a (min x b)) (by fun_prop)
    (fun _ => ⟨le_max_left _ _,max_le h (min_le_right _ _)⟩)

theorem clamp_agree (hx : x ∈ Icc a b) : clampFun f a b x=f x := by
  rw [clampFun,min_eq_left hx.2,max_eq_right hx.1]

theorem clamp_deriv (hd : HasDerivAt f d x) (hx : x ∈ Ioo a b) :
    HasDerivAt (clampFun f a b) d x := by
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using clamp_agree (Ioo_subset_Icc_self hy)

def prim (f : ℝ → ℝ) (a x : ℝ) := ∫ t in a..x, f t
theorem prim_deriv (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (prim f a) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem prim_continuous (hf : Continuous f) (a : ℝ) : Continuous (prim f a) :=
  continuous_iff_continuousAt.mpr (fun x => (prim_deriv hf a x).continuousAt)

theorem uniform_dominates (hab : a ≤ b) (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x ∧ 0 ≤ deriv f x)
    (hc : ∀ x ∈ Icc a b, 0 ≤ c+prim g a x) (hm : c+prim g a b=0) :
    (∫ x in a..b, f x*g x) ≤ -f a*c := by
  let w := fun x => prim (f*g) a x-f x*(c+prim g a x)
  have hw (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt w (-deriv f x*(c+prim g a x)) x := by
    refine HasDerivAt.congr_deriv ((prim_deriv (hf.fun_mul hg) a x).fun_sub (((hd x hx).1.hasDerivAt).fun_mul
      ((prim_deriv hg a x).const_add c))) (Eq.symm ?_)
    ring
  have ha : AntitoneOn w (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact ((prim_continuous (hf.mul hg) a).sub
        (hf.mul (continuous_const.add (prim_continuous hg a)))).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact (hw x hx).differentiableAt.differentiableWithinAt
    intro x hx
    rw [interior_Icc] at hx
    rw [(hw x hx).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hd x hx).2)
      (hc x (Ioo_subset_Icc_self hx))
  have hh := ha (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  unfold w at hh
  rw [hm,mul_zero,sub_zero,show prim g a a = 0 by simp [prim],
    show prim (f*g) a a = 0 by simp [prim],add_zero,zero_sub,← neg_mul] at hh
  exact hh
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentUniform.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Outer Outer.Debit

theorem cdf_initial (hp : p.σ=5) (h : a < b) (hm : m=meanX p a b)
    (hx : x ∈ Icc m b) :
    (b-m)*Source.mass p a m +
      prim (fun y => (b-m)*dens p y-Source.mass p a b) m x =
      (b-m)*Source.mass p a x-(x-m)*Source.mass p a b := by
  have h₀ : m ∈ Ioo a b := hm.symm ▸ mean_inside hp h
  have hi := integrate_density p (fun _ => 1) hx.1
  rw [setIntegral_const,smul_eq_mul,mul_one] at hi
  simp only [one_mul] at hi
  have hc := continuous_dens hp
  have ha := mass_sums p (a:=a) (x:=m) (b:=x) ⟨h₀.1.le,hx.1⟩
  erw [prim,intervalIntegral.integral_sub ((continuous_const.mul hc).intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    smul_eq_mul,← hi,← ha]
  unfold Source.mass
  ring

theorem compare_uniform (hp : p.σ=5) (h : a < b) (hm : m=meanX p a b)
    (hf : Continuous f) (hmf : MonotoneOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x ∧ 0 ≤ deriv f x) :
    (b-m)*(∫ x in Ioc a b, f x ∂p.source) ≤ Source.mass p a b * (∫ x in m..b, f x) := by
  have hm' : m ∈ Ioo a b := hm.symm ▸ mean_inside hp h
  have hg := continuous_dens hp
  let g := fun y => (b-m)*dens p y-Source.mass p a b
  have hc : Continuous g := by unfold g; fun_prop
  let k := (b-m)*Source.mass p a m
  have h₁ (x : ℝ) (hx : x ∈ Icc m b) : 0 ≤ k + prim g m x := by
    unfold k g
    rw [cdf_initial hp h hm hx,hm]
    exact sub_nonneg.mpr (residual_life hp ⟨hm'.1.le.trans hx.1,hx.2⟩)
  have h₂ : k+prim g m b=0 := by
    unfold k g
    rw [cdf_initial hp h hm (right_mem_Icc.mpr hm'.2.le),sub_self]
  have hu := uniform_dominates hm'.2.le hf hc
    (fun x hx => hd x ⟨hm'.1.trans hx.1,hx.2⟩) h₁ h₂
  have he (x : ℝ) : f x*g x=(b-m)*(f x*dens p x)-Source.mass p a b*f x := by
    unfold g;ring
  simp_rw [he] at hu
  erw [intervalIntegral.integral_sub ((continuous_const.mul (hf.mul hg)).intervalIntegrable _ _)
    ((continuous_const.mul hf).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,← integrate_density p _ hm'.2.le] at hu
  have hi := hf.integrableOn_Icc (μ:=p.source) (a:=a) (b:=m) |>.mono_set Ioc_subset_Icc_self
  have hj := hf.integrableOn_Icc (μ:=p.source) (a:=m) (b:=b) |>.mono_set Ioc_subset_Icc_self
  have h₃ := setIntegral_mono_on hi (integrable_const (f m)) measurableSet_Ioc
    (fun x hx => hmf ⟨hx.1.le,hx.2.trans hm'.2.le⟩ (Ioo_subset_Icc_self hm') hx.2)
  rw [setIntegral_const,smul_eq_mul] at h₃
  rw [← Ioc_union_Ioc_eq_Ioc hm'.1.le hm'.2.le,setIntegral_union
    (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi hj]
  unfold k Source.mass at hu
  unfold Source.mass
  linarith only [hu,mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hm'.2.le)]
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentTriangle.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Outer

theorem triangle_integral (a b s : ℝ) :
    (∫ x in a..b, s*(x-a)) = s*(b-a)^2/2 := by
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (continuous_id'.intervalIntegrable _ _) intervalIntegrable_const,integral_id,
    intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem triangular (hf : Branch f a b) (hl : ∀ x ∈ Ioo a b, 0.021 ≤ deriv f x)
    (ht : θ ∈ Icc a b) (hc : c ∈ Icc a b) :
    0.04*0.021*(c-θ)^2 ≤ lossCredit f θ c ∧ lossCredit f θ c ≤ 0.04*0.042*(c-θ)^2 := by
  have h1 : IntervalIntegrable (fun x => f x-f θ) volume θ c :=
    (hf.continuous.sub continuousOn_const |>.mono (uIcc_subset_Icc ht hc)).intervalIntegrable
  have h2 (s : ℝ) : IntervalIntegrable (fun x => s*(x-θ)) volume θ c :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h3 : (∫ x in θ..c, 0.021*(x-θ)) ≤ (∫ x in θ..c, f x-f θ) ∧
      (∫ x in θ..c, f x-f θ) ≤ (∫ x in θ..c, 0.042*(x-θ)) := by
    rcases le_total θ c with h|h
    · exact ⟨intervalIntegral.integral_mono_on h (h2 _) h1
        (fun x hx => (secant hf hl ht.1 (hx.2.trans hc.2) hx.1).1),
      intervalIntegral.integral_mono_on h h1 (h2 _)
        (fun x hx => (secant hf hl ht.1 (hx.2.trans hc.2) hx.1).2)⟩
    simp only [intervalIntegral.integral_symm (a:=c) (b:=θ),neg_le_neg_iff]
    refine ⟨intervalIntegral.integral_mono_on h h1.symm (h2 _).symm (fun x hx => ?_),
      intervalIntegral.integral_mono_on h (h2 _).symm h1.symm (fun x hx => ?_)⟩
    · linarith only [(secant hf hl (hc.1.trans hx.1) ht.2 hx.2).1]
    linarith only [(secant hf hl (hc.1.trans hx.1) ht.2 hx.2).2]
  rw [triangle_integral,triangle_integral] at h3
  unfold lossCredit
  constructor <;> linarith only [h3.1,h3.2]

theorem center_price (ht : Remote.Policy p T h) (hk : p.k^2=0.04) (hf : Branch f a b)
    (ho : ∀ x ∈ Icc a b, Opt (p.k^2) (R h) x (f x))
    (hl : ∀ x ∈ Ioo a b, 0.021 ≤ deriv f x)
    (hθ : θ ∈ Icc a b) (hc : c ∈ Icc a b) (he : f θ=θ) (hr : R h θ ≤ 0.16) :
    Outer.minimum (p.k^2) (R h) c ∈ Icc (0.04*0.958*(c-θ)^2) (0.16+0.04*0.979*(c-θ)^2) := by
  have h1 := triangular hf hl hθ hc
  rw [endpoint ht hk hf ho hθ hc,he]
  constructor <;> linarith only [h1.1,h1.2,hr,R_nn h θ]
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentCredit.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Outer Outer.Debit Outer.Debit.Late

theorem credit_max (hf : Branch f a b) (ht : θ ∈ Icc a b) (hy : y ∈ Icc a b) (hx : x ∈ Icc a b) :
    (∫ u in y..x, f u-f θ) ≤ (∫ u in θ..x, f u-f θ) := by
  have hi (u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
      IntervalIntegrable (fun t => f t-f θ) volume u v :=
    ((hf.continuous.sub continuousOn_const).mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi θ y ht hy) (hi y x hy hx),
    le_add_iff_nonneg_left]
  rcases le_total θ y with he|he
  · exact intervalIntegral.integral_nonneg he
      (fun u hu => (hf.difference ht.1 (hu.2.trans hy.2) hu.1).1)
  rw [intervalIntegral.integral_symm,← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_nonneg he (fun u hu => by
    have hh := (hf.difference (hy.1.trans hu.1) ht.2 hu.2).1
    linarith only [hh])

theorem residual_centered (p : Parameters) (h : a < b) (hf : Branch f a b)
    (he : f θ=intervalMean p f a b) (hm : m=meanX p a b) :
    (∫ x in Ioc a b, f x-f θ-0.021*(x-m) ∂p.source)=0 := by
  have hs : IntegrableOn (fun x => f x-f θ) (Ioc a b) p.source :=
    (hf.integrable p).sub (integrable_const _)
  have hu : IntegrableOn (fun x => x-m) (Ioc a b) p.source :=
    (raw_int p).integrableOn.sub (integrable_const _)
  rw [integral_sub hs (hu.const_mul _),integral_const_mul,he,hm,mean_eq p h,
    show (fun x : ℝ => x-(a+Source.mean p a b))=(fun x => x-a-Source.mean p a b) from
      funext (fun x => by ring),source_center p h,mul_zero,sub_zero]
  exact fluctuation_zero p h hf

theorem credit_floor (hp : p.σ=5) (h : a < b) (hf : Branch f a b)
    (hl : ∀ x ∈ Ioo a b, 0.021 ≤ deriv f x)
    (ht : θ ∈ Icc a b) (he : f θ=intervalMean p f a b) :
    0.04*0.021*(b-meanX p a b)^2 ≤ lossCredit f θ b := by
  let m := meanX p a b
  let g := fun x => f x-f θ-0.021*(x-m)
  have hg : ContinuousOn g (Icc a b) := (hf.continuous.sub continuousOn_const).sub
    (continuous_const.mul (continuous_id'.sub continuous_const)).continuousOn
  have hm : m ∈ Icc a b := Ioo_subset_Icc_self (mean_inside hp h)
  have hh := compare_uniform hp h (m:=m) rfl (clamp_continuous hg h.le)
    (by
      intro x hx y hy hxy
      rw [clamp_agree hx,clamp_agree hy]
      unfold g
      linarith only [(secant hf hl hx.1 hy.2 hxy).1])
    (by
      intro x hx
      have hd : HasDerivAt g (deriv f x-0.021) x := by
        convert ((hf.derivs x hx).1.hasDerivAt.sub_const (f θ)).sub
          (((hasDerivAt_id' x).sub_const m).const_mul 0.021) using 1
        ring
      have he' := clamp_deriv hd hx
      exact ⟨he'.differentiableAt,by rw [he'.deriv]; exact sub_nonneg.mpr (hl x hx)⟩)
  have h₁ : (∫ x in Ioc a b, clampFun g a b x ∂p.source)=0 := by
    refine Eq.trans ?_ (residual_centered p h hf he rfl)
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using
      clamp_agree (f:=g) (Ioc_subset_Icc_self hx)
  have h₂ : (∫ x in m..b, clampFun g a b x)=(∫ x in m..b, g x) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hm.2]
    exact fun x hx => clamp_agree (Icc_subset_Icc hm.1 le_rfl hx)
  rw [h₁,h₂,mul_zero] at hh
  have h₃ := nonneg_of_mul_nonneg_right hh (Source.pos p h)
  have hi : IntervalIntegrable (fun t => f t-f θ) volume m b :=
    ((hf.continuous.sub continuousOn_const).mono (uIcc_subset_Icc hm (right_mem_Icc.mpr h.le))).intervalIntegrable
  unfold g at h₃
  rw [intervalIntegral.integral_sub hi (Continuous.intervalIntegrable (by fun_prop) _ _),
    triangle_integral] at h₃
  change 0.04*0.021*(b-m)^2 ≤ _
  unfold lossCredit
  linarith only [h₃,credit_max hf ht hm (right_mem_Icc.mpr h.le)]
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentPrice.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Outer Outer.Debit Outer.Debit.Late

theorem credit_split (hf : Branch f a b) (ht : θ ∈ Icc a b) (hy : y ∈ Icc a b)
    (hx : x ∈ Icc a b) :
    lossCredit f θ x - 0.08*(x-θ)*(f y-f θ)=lossCredit f y x-lossCredit f y θ := by
  have hi (r s : ℝ) (hr : r ∈ Icc a b) (hs : s ∈ Icc a b) :
      IntervalIntegrable f volume r s :=
    (hf.continuous.mono (uIcc_subset_Icc hr hs)).intervalIntegrable
  rw [lossCredit,lossCredit,lossCredit,
    intervalIntegral.integral_sub (hi θ x ht hx) intervalIntegrable_const,
    intervalIntegral.integral_sub (hi y x hy hx) intervalIntegrable_const,
    intervalIntegral.integral_sub (hi y θ hy ht) intervalIntegrable_const,
    ← intervalIntegral.integral_add_adjacent_intervals (hi y θ hy ht) (hi θ x ht hx)]
  simp only [intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem credit_upper (p : Parameters) (h : a < b) (hf : Branch f a b)
    (hl : ∀ x ∈ Ioo a b, 0.021 ≤ deriv f x)
    (ht : θ ∈ Icc a b) (he : f θ=intervalMean p f a b) (hx : x ∈ Icc a b) :
    lossCredit f θ x ≤ 0.04*(0.042*(x-meanX p a b)^2+(0.042-0.021)*Source.variance p a b) := by
  have h1 (t : ℝ) : IntegrableOn (fun y => (t-y)^2) (Ioc a b) p.source :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun y => f y-f θ) (Ioc a b) p.source :=
    (hf.integrable p).sub (integrable_const _)
  have hh : (∫ y in Ioc a b, lossCredit f θ x - 0.08*(x-θ)*(f y-f θ) ∂p.source) ≤
      (∫ y in Ioc a b, 0.04*0.042*(x-y)^2 - 0.04*0.021*(θ-y)^2 ∂p.source) := by
    apply setIntegral_mono_on ((integrable_const _).sub (h2.const_mul _))
      (((h1 x).const_mul _).sub ((h1 θ).const_mul _)) measurableSet_Ioc
    intro y hy
    have hy' := Ioc_subset_Icc_self hy
    simp only [Pi.sub_apply]
    rw [credit_split hf ht hy' hx]
    exact sub_le_sub (triangular hf hl hy' hx).2 (triangular hf hl hy' ht).1
  have hz : (∫ y in Ioc a b, f y-f θ ∂p.source)=0 := by
    rw [he]
    exact fluctuation_zero p h hf
  rw [integral_sub (integrable_const _) (h2.const_mul _),integral_const_mul,hz,mul_zero,sub_zero,
    setIntegral_const,smul_eq_mul,integral_sub ((h1 x).const_mul _) ((h1 θ).const_mul _),
    integral_const_mul,integral_const_mul,centered_moment p h,centered_moment p h] at hh
  apply le_of_mul_le_mul_right _ (Source.pos p h)
  rw [mean_eq p h]
  change Source.mass p a b*lossCredit f θ x ≤ _ at hh
  linarith only [hh,mul_nonneg (sq_nonneg (θ-a-Source.mean p a b)) (Source.pos p h).le]

theorem debit (hp : p.σ=5) (h : a < b) (hf : Branch f a b)
    (hl : ∀ x ∈ Ioo a b, 0.021 ≤ deriv f x) :
    ∃ θ ∈ Icc a b, f θ=intervalMean p f a b ∧
      0.04*0.021*(b-meanX p a b)^2 ≤ lossCredit f θ b ∧
      lossCredit f θ b ≤ 0.04*(0.042*(b-meanX p a b)^2+(0.042-0.021)*Source.variance p a b) := by
  obtain ⟨θ,ht,he⟩ := realizes p hf h
  exact ⟨θ,ht,he,credit_floor hp h hf hl ht he,
    credit_upper p h hf hl ht he (right_mem_Icc.mpr h.le)⟩
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentReflect.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Outer Outer.Debit
def reverseLaw (f : ℝ → ℝ) (x : ℝ) := -f (-x)

theorem reverse_int (hp : p.σ=5) (h : a < b) (f : ℝ → ℝ) :
    (∫ x in Ioc (-b) (-a), f (-x) ∂p.source) = (∫ x in Ioc a b, f x ∂p.source) := by
  rw [integrate_density p _ (neg_le_neg h.le),integrate_density p _ h.le]
  have he := intervalIntegral.integral_comp_neg (a:= -b) (b:= -a)
    (fun x => f x*dens p x)
  simp only [neg_neg,Geo.dens_exp hp,neg_sq] at he ⊢
  exact he

theorem reverse_mean (hp : p.σ=5) (h : a < b) (f : ℝ → ℝ) :
    intervalMean p (reverseLaw f) (-b) (-a)= -intervalMean p f a b := by
  have hm := reverse_int hp h (fun _ => 1)
  simp only [setIntegral_const,smul_eq_mul,mul_one] at hm
  rw [intervalMean,intervalMean,hm]
  unfold reverseLaw
  rw [integral_neg,reverse_int hp h,neg_div]

theorem reverse_id (hp : p.σ=5) (h : a < b) :
    meanX p (-b) (-a) = -meanX p a b := by
  simpa only [meanX,show reverseLaw id=id by ext; simp [reverseLaw]] using reverse_mean hp h id

theorem reverse_branch (hf : Branch f a b) (hl : ∀ x ∈ Ioo a b, 0.021 ≤ deriv f x) :
    Branch (reverseLaw f) (-b) (-a) ∧
      ∀ x ∈ Ioo (-b) (-a), 0.021 ≤ deriv (reverseLaw f) x := by
  have he (x : ℝ) (hx : x ∈ Ioo (-b) (-a)) : -x ∈ Ioo a b :=
    ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hd (x : ℝ) (hx : x ∈ Ioo (-b) (-a)) :
      HasDerivAt (reverseLaw f) (deriv f (-x)) x := by
    refine HasDerivAt.congr_deriv ((((hf.derivs _ (he x hx)).1.hasDerivAt).comp x (hasDerivAt_id' x).neg).neg) (Eq.symm ?_)
    ring
  refine ⟨⟨?_,?_⟩,?_⟩
  · refine (hf.continuous.comp continuous_neg.continuousOn ?_).neg
    intro x hx
    change -x ∈ Icc a b
    exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
  · intro x hx
    exact ⟨(hd x hx).differentiableAt,by rw [(hd x hx).deriv]; exact (hf.derivs _ (he x hx)).2⟩
  intro x hx
  rw [(hd x hx).deriv]
  exact hl _ (he x hx)

theorem reverse_credit (f : ℝ → ℝ) (θ a : ℝ) :
    lossCredit (reverseLaw f) (-θ) (-a)=lossCredit f θ a := by
  have he := intervalIntegral.integral_comp_neg (a:= -θ) (b:= -a)
    (fun x => -(f x-f θ))
  simp only [neg_neg,intervalIntegral.integral_neg] at he
  rw [lossCredit,lossCredit,intervalIntegral.integral_symm (a:=a) (b:=θ)]
  unfold reverseLaw
  simp only [neg_neg,neg_sub_neg]
  simp_rw [show ∀ x, f θ-f (-x) = -(f (-x)-f θ) by intro x;ring,intervalIntegral.integral_neg]
  rw [he]

theorem credit_left (hp : p.σ=5) (h : a < b) (hf : Branch f a b)
    (hl : ∀ x ∈ Ioo a b, 0.021 ≤ deriv f x)
    (ht : θ ∈ Icc a b) (he : f θ=intervalMean p f a b) :
    0.04*0.021*(a-meanX p a b)^2 ≤ lossCredit f θ a := by
  obtain ⟨hf',hl'⟩ := reverse_branch hf hl
  have he' : reverseLaw f (-θ)=intervalMean p (reverseLaw f) (-b) (-a) := by
    rw [reverseLaw,neg_neg,he,reverse_mean hp h]
  have hx := credit_floor hp (neg_lt_neg h) hf' hl'
    ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩ he'
  rw [reverse_id hp h,reverse_credit,show -a- -meanX p a b= -(a-meanX p a b) by ring,neg_sq] at hx
  exact hx
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentSwitchTie.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Outer Outer.Debit Outer.Debit.Late

def creditRange (p : Parameters) (a b c : ℝ) :=
  Icc (0.04*0.021*(c-meanX p a b)^2)
    (0.04*(0.042*(c-meanX p a b)^2+(0.042-0.021)*Source.variance p a b))

theorem endpoint_tie (ht : Remote.Policy p T h) (hk : p.k^2=0.04) (hp : p.σ=5)
    (ha : a < c) (hb : c < b) (hf : Branch f a c) (hg : Branch g c b)
    (hl : ∀ x ∈ Ioo a c, 0.021 ≤ deriv f x) (hr : ∀ x ∈ Ioo c b, 0.021 ≤ deriv g x)
    (hf' : ∀ x ∈ Icc a c, Opt (p.k^2) (R h) x (f x))
    (hg' : ∀ x ∈ Icc c b, Opt (p.k^2) (R h) x (g x)) :
    let l := intervalMean p f a c
    let r := intervalMean p g c b
    ∃ A ∈ creditRange p a c c, ∃ B ∈ creditRange p c b c,
      Outer.minimum (p.k^2) (R h) c = 0.04*(c-l)^2+R h l-A ∧
      Outer.minimum (p.k^2) (R h) c = 0.04*(c-r)^2+R h r-B ∧
      0.08*(r-l)*(c-(l+r)/2) = R h r-R h l+A-B := by
  obtain ⟨x,hx,hf₀,hf₁,hf₂⟩ := debit hp ha hf hl
  obtain ⟨y,hy,hg₀⟩ := realizes p hg hb
  have hg₁ := credit_left hp hb hg hr hy hg₀
  have hg₂ := credit_upper p hb hg hr hy hg₀ (left_mem_Icc.mpr hb.le)
  have ha' := endpoint ht hk hf hf' hx (right_mem_Icc.mpr ha.le)
  have hb' := endpoint ht hk hg hg' hy (left_mem_Icc.mpr hb.le)
  rw [hf₀] at ha'
  rw [hg₀] at hb'
  refine ⟨_,⟨hf₁,hf₂⟩,_,⟨hg₁,hg₂⟩,ha',hb',?_⟩
  linarith only [ha',hb']

theorem deficit_split (hf : Branch f a b) (hl : ∀ x ∈ Ioo a b, 0.021 ≤ deriv f x)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (h : x ≤ y) :
    0 ≤ (f y-0.021*y)-(f x-0.021*x) ∧
    (f y-0.021*y)-(f x-0.021*x) ≤ (0.042-0.021)*(y-x) := by
  obtain ⟨ha,hb⟩ := secant hf hl hx.1 hy.2 h
  constructor <;> linarith only [ha,hb]

theorem deficit_plus (hf : Branch f a b) (hl : ∀ x ∈ Ioo a b, 0.021 ≤ deriv f x)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    max ((f x-0.021*x)-(f y-0.021*y)) 0 ≤ (0.042-0.021)*max (x-y) 0 := by
  rcases le_total y x with h|h
  · obtain ⟨ha,hb⟩ := deficit_split hf hl hy hx h
    rw [max_eq_left ha,max_eq_left (sub_nonneg.mpr h)]
    exact hb
  have ha := (deficit_split hf hl hx hy h).1
  rw [max_eq_right (by linarith only [ha] : (f x-0.021*x)-(f y-0.021*y) ≤ 0),
    max_eq_right (sub_nonpos.mpr h),mul_zero]
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentDeficit.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Outer Outer.Debit Outer.Debit.Late

def residualSlope (f : ℝ → ℝ) (x : ℝ) := f x-0.021*x

theorem deficit_mean (p : Parameters) (hf : Branch f a b)
    (hl : ∀ x ∈ Ioo a b, 0.021 ≤ deriv f x) (hab : a < b) (hx : x ∈ Icc a b) :
    max (residualSlope f x-intervalMean p (residualSlope f) a b) 0 ≤
      intervalMean p (fun y => max (residualSlope f x-residualSlope f y) 0) a b ∧
    intervalMean p (fun y => max (residualSlope f x-residualSlope f y) 0) a b ≤
      (0.042-0.021)*intervalMean p (fun y => max (x-y) 0) a b := by
  let H := residualSlope f
  have hc : ContinuousOn H (Icc a b) := hf.continuous.sub (by fun_prop)
  have hi := (array_int p hc).1
  have hm : Continuous (fun t : ℝ => max (H x-t) 0) := by fun_prop
  have hh : ContinuousOn (fun y => max (H x-H y) 0) (Icc a b) := hm.comp_continuousOn hc
  have hj := (array_int p hh).1
  have hk : ContinuousOn (fun y => max (x-y) 0) (Icc a b) := by fun_prop
  have hp := interval_mass_pos p hab
  unfold intervalMean
  constructor
  · apply max_le
    · have ha (u : ℝ) : H x-u/p.source.real (Ioc a b) =
          (H x*p.source.real (Ioc a b)-u)/p.source.real (Ioc a b) := by
        rw [sub_div,mul_div_cancel_right₀ _ hp.ne']
      change H x-_ ≤ _
      rw [ha,div_le_div_iff_of_pos_right hp]
      have he : H x*p.source.real (Ioc a b) = ∫ _ in Ioc a b, H x ∂p.source := by
        rw [setIntegral_const,smul_eq_mul,mul_comm]
      rw [he,←integral_sub (integrable_const _) hi]
      exact integral_mono ((integrable_const _).sub hi) hj fun _ => le_max_left _ _
    exact div_nonneg (integral_nonneg fun _ => le_max_right _ _) hp.le
  rw [←mul_div_assoc,div_le_div_iff_of_pos_right hp,←integral_const_mul]
  refine setIntegral_mono_on hj ((array_int p hk).1.const_mul _) measurableSet_Ioc ?_
  exact fun y hy => deficit_plus hf hl hx (Ioc_subset_Icc_self hy)
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentBorder.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

section
open TableBound

theorem cross_exponent (ha : 0 ≤ a) (hb : 0 ≤ b) (D y : ℝ) :
    -((y+D/2+a)^2+(D/2+b-y)^2)/4 ≤ -D^2/8-D*(a+b)/4-y^2/4 := by
  linarith only [sq_nonneg (y+a-b),mul_nonneg ha hb]

theorem cross_poly (hd : 0 ≤ D) (ha : 0 ≤ a) (hb : 0 ≤ b) (y : ℝ) :
    |poly (y+D/2+a) (D/2+b-y)| ≤ (D+1+a+b+2*|y|)^3 := by
  let m := D+a+b+2*|y|
  have hm : 0 ≤ m := by unfold m; positivity
  have hl : |y+D/2+a| ≤ m := by
    unfold m
    exact abs_le.mpr ⟨by linarith [neg_le_abs y,abs_nonneg y], by linarith [le_abs_self y,abs_nonneg y]⟩
  have hr : |D/2+b-y| ≤ m := by
    unfold m
    exact abs_le.mpr ⟨by linarith [le_abs_self y,abs_nonneg y], by linarith [neg_le_abs y,abs_nonneg y]⟩
  have hx : |y+D/2+a+(D/2+b-y)| ≤ m := by
    unfold m
    exact abs_le.mpr ⟨by linarith [abs_nonneg y],by linarith [abs_nonneg y]⟩
  rw [poly,abs_mul]
  refine le_trans (mul_le_mul hx (abs_sub _ _) (abs_nonneg _) hm) ?_
  rw [abs_mul,abs_one]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul hl hr (abs_nonneg _) hm) le_rfl) hm) ?_
  rw [show D+1+a+b+2*|y|=m+1 by unfold m;ring]
  linarith only [sq_nonneg m,hm]

theorem cross_decay (hd : 8.4 ≤ D) (hu : D+1 ≤ B) (ht : 0 ≤ t) :
    exp (-D*t/4)*(B+t)^3 ≤ B^3 := by
  have hp : 0 < B := by linarith
  have h1 : B+t ≤ B * exp (t/B) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t/B)) hp.le
    rw [mul_add,mul_div_cancel₀ _ hp.ne'] at h
    linarith
  have h2 : 3*(t/B) ≤ D*t/4 := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    have hh : 12 ≤ D*B := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hh ht]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 3) (Real.exp_pos _).le) ?_
  rw [mul_pow,mul_left_comm,←Real.exp_nat_mul,←Real.exp_add]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by norm_num; linarith))

def farDensity (D y : ℝ) :=
  unitFactor*exp (-D^2/8)*exp (-y^2/4)*(D+1+2*|y|)^3

theorem far_point (hd : 8.4 ≤ D) (ha : 0 ≤ a) (hb : 0 ≤ b) (y : ℝ) :
    Real.sqrt (bell (y+D/2+a)*bell (D/2+b-y))*|poly (y+D/2+a) (D/2+b-y)| ≤
      farDensity D y := by
  let e := -((y+D/2+a)^2+(D/2+b-y)^2)/4
  have hu : 0 < unitFactor := norm_pos
  have he : Real.sqrt (bell (y+D/2+a)*bell (D/2+b-y)) = unitFactor*exp e := by
    rw [bell_eq,bell_eq,Quad.shape,Quad.shape,← Real.sqrt_sq (show 0 ≤ unitFactor*exp e by positivity),mul_pow,
      mul_mul_mul_comm,←Real.exp_add,←Real.exp_nat_mul]
    rw [sq]
    unfold e
    norm_num
    ring_nf
  rw [he]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (cross_exponent ha hb D y)) hu.le)
    (cross_poly (by linarith : 0 ≤ D) ha hb y) (abs_nonneg _) (by positivity)) ?_
  have hh := cross_decay hd (B:=D+1+2*|y|) (by linarith [abs_nonneg y]) (add_nonneg ha hb)
  unfold farDensity
  rw [show -D^2/8-D*(a+b)/4-y^2/4= -D^2/8+-y^2/4+-D*(a+b)/4 by ring,
    Real.exp_add,Real.exp_add,show D+1+a+b+2*|y|=D+1+2*|y|+(a+b) by ring]
  linarith only [mul_le_mul_of_nonneg_left hh
    (show 0 ≤ unitFactor*exp (-D^2/8)*exp (-y^2/4) by positivity)]
end

section
open TableBound

def farPolynomial (B : ℝ) := B^3+7*B^2+24*B+37

theorem scale_far (D z : ℝ) : farDensity D (Real.sqrt 2*z) =
    exp (-D^2/8)*(shapeFar (D+1) z*bell z) := by
  rw [farDensity,bell_eq,Quad.shape,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    show -(2*z^2)/4= -(z^2/2) by ring,shapeFar]
  ring

theorem far_integral (hd : 8.4 ≤ D) :
    Integrable (farDensity D) ∧
    (∫ y, farDensity D y)/0.16 ≤ 8.84*exp (-D^2/8)*farPolynomial (D+1) := by
  have hs : 0 < Real.sqrt 2 := by positivity
  obtain ⟨hi,he⟩ := far_average (D+1)
  rw [(Resolution.unit_pdf _).1] at hi
  rw [(Resolution.unit_pdf _).2] at he
  have hh := Measure.integral_comp_mul_left (farDensity D) (Real.sqrt 2)
  simp_rw [scale_far] at hh
  rw [integral_const_mul,he,smul_eq_mul,abs_of_pos (inv_pos.mpr hs),← div_eq_inv_mul,
    eq_div_iff hs.ne'] at hh
  refine ⟨(integrable_comp_mul_left_iff _ hs.ne').mp ?_,?_⟩
  · simp_rw [scale_far]
    exact hi.const_mul _
  obtain ⟨h1,_,_,h2,h3⟩ := far_constants
  rw [← hh]
  let W := (D+1)^3+12*Real.sqrt 2*unitFactor*(D+1)^2+24*(D+1)+64*Real.sqrt 2*unitFactor
  have hw : W ≤ farPolynomial (D+1) := by
    unfold W farPolynomial
    linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg (D+1)), h3]
  have hu : 0 ≤ W := by
    have ha : 0 < D := by linarith
    have h := norm_pos
    unfold W
    positivity
  calc
    _ = Real.sqrt 2/0.16*exp (-D^2/8)*W := by unfold W;ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) hw hu (by positivity)

theorem cross_gap (hg : G-0.5 ≤ t-x) (hp : 4.2 ≤ x-v)
    (hp' : P-0.5 ≤ x-v) (hj : 8.4 ≤ t-v) :
    max 8.4 (G+max 4.2 (P-0.5)-0.5) ≤ t-v := by
  have hh := max_le hp hp'
  exact max_le hj (by linarith only [hh,hg])

theorem cross_range (ha : D ≤ t-v) (hb : 4.2 ≤ v-x) : D+4.2 ≤ t-x := by linarith

theorem cross_weights (hq : 0 < q) (hl : a ≤ 1) (hb : b=(k-q)/q)
    (hu : u=a/k) (hk : 0 < k) (ht : t=A/q) (hn : n=B/q) :
    a*q/q^2 = u*(1+b) ∧ a*q/q^2 ≤ 1/q ∧ A*B/q^2=t*n := by
  subst b u t n
  constructor
  · field_simp; ring
  constructor
  · rw [sq,mul_div_mul_right _ _ hq.ne']
    exact div_le_div_of_nonneg_right hl hq.le
  rw [div_mul_div_comm,sq]
end

section
open TableBound

theorem translated_bell (u y : ℝ) : gaussianPDFReal u 1 y = bell (y-u) := by
  rw [bell,normalize,normalize]
  unfold Wits.Gaussian.W
  congr 2
  ring

theorem far_interaction (μ : Measure ℝ) [IsProbabilityMeasure μ] (hd : 8.4 ≤ D)
    (hl : u ≤ m-D/2) (hr : m+D/2 ≤ v) (y : ℝ) :
    ‖interaction μ u v y‖ ≤
      farDensity D (y-m) / density μ y *
      (Real.sqrt (gaussianPDFReal u 1 y)*Real.sqrt (gaussianPDFReal v 1 y)) := by
  have hh := far_point hd (sub_nonneg.mpr hl) (sub_nonneg.mpr hr) (y-m)
  rw [show y-m+D/2+(m-D/2-u)=y-u by ring,
      show D/2+(v-(m+D/2))-(y-m)=v-y by ring,← translated_bell u y,
      show bell (v-y) = gaussianPDFReal v 1 y by rw [translated_bell,←bell_neg (y-v),neg_sub],
      Real.sqrt_mul (gaussianPDFReal_nonneg ..)] at hh
  rw [Real.norm_eq_abs,interaction,abs_mul,abs_of_nonneg (overlap_pos _ _ _ _),overlap,
    div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (density_pos _ _).le
  have ht := mul_le_mul_of_nonneg_right hh
    (mul_nonneg (Real.sqrt_nonneg (gaussianPDFReal u 1 y)) (Real.sqrt_nonneg (gaussianPDFReal v 1 y)))
  rw [mul_right_comm _ |poly _ _|,←sq,mul_pow,Real.sq_sqrt (gaussianPDFReal_nonneg ..),
    Real.sq_sqrt (gaussianPDFReal_nonneg ..)] at ht
  exact ht

variable {ρ ξ : Measure ℝ} [IsFiniteMeasure ρ] [IsFiniteMeasure ξ]

theorem far_sum (hs : ρ+ξ ≤ μ) (hd : 8.4 ≤ D)
    (hl : ∀ᵐ u ∂ρ, u ≤ m-D/2) (hr : ∀ᵐ v ∂ξ, m+D/2 ≤ v) (y : ℝ) :
    ‖pairSum μ ρ ξ y‖ ≤ farDensity D (y-m)*(Real.sqrt (ρ.real univ*ξ.real univ)/2) := by
  let c := farDensity D (y-m) / density μ y
  have hu : 0 ≤ farDensity D (y-m) := by
    have hu := norm_pos
    have ht : 0 < D := by linarith
    unfold farDensity
    positivity
  refine le_trans (b:=∫ v, c*rootMass ρ y*Real.sqrt (gaussianPDFReal v 1 y) ∂ξ) ?_ ?_
  · apply norm_integral_le_of_norm_le ((root_cs ξ y).1.const_mul _)
    filter_upwards [hr] with v hv
    change ‖∫ u, interaction μ u v y ∂ρ‖ ≤ c*rootMass ρ y*Real.sqrt (gaussianPDFReal v 1 y)
    rw [rootMass,← integral_const_mul,← integral_mul_const]
    apply norm_integral_le_of_norm_le (((root_cs ρ y).1.const_mul _).mul_const _)
    filter_upwards [hl] with u hu'
    rw [mul_assoc]
    exact far_interaction μ hd hu' hv y
  rw [integral_const_mul,← rootMass]
  exact le_trans (le_of_eq (show c*rootMass ρ y*rootMass ξ y =
    farDensity D (y-m)*(rootMass ρ y*rootMass ξ y / density μ y) by unfold c;ring))
    (mul_le_mul_of_nonneg_left (root_factor hs y) hu)

theorem far_bound (hs : ρ+ξ ≤ μ) (hd : 8.4 ≤ D) (hq : 0 < q)
    (hl : ∀ᵐ u ∂ρ, u ≤ m-D/2) (hr : ∀ᵐ v ∂ξ, m+D/2 ≤ v) :
    |∫ y, pairSum μ ρ ξ y|/(0.08*q) ≤
    8.84*Real.sqrt (ρ.real univ*ξ.real univ)/q*exp (-D^2/8)*farPolynomial (D+1) := by
  let C := Real.sqrt (ρ.real univ*ξ.real univ)
  obtain ⟨hi,he⟩ := far_integral hd
  have hm : Integrable (fun y => farDensity D (y-m)) := by
    simpa only [sub_eq_add_neg] using hi.comp_add_right (-m)
  have hh := norm_integral_le_of_norm_le (hm.mul_const (C/2)) (.of_forall (far_sum hs hd hl hr))
  rw [Real.norm_eq_abs,integral_mul_const,integral_sub_right_eq_self] at hh
  rw [div_le_iff₀ (by positivity)]
  refine hh.trans ?_
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have ht := mul_le_mul_of_nonneg_right he (show 0 ≤ 0.08*C by positivity)
  unfold C at *
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
    ← mul_assoc _ _ q,mul_div_cancel_right₀ _ hq.ne']
  convert ht using 1 <;> norm_num <;> ring
end

section
variable {ρ ξ : Measure ℝ} [IsFiniteMeasure ρ] [IsFiniteMeasure ξ]
def gauged (ρ : Measure ℝ) (f : ℝ → ℝ) (y : ℝ) :=
  ∫ u, f (y-u)*gaussianPDFReal u 1 y ∂ρ

theorem gauge (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hm : Measurable f) (hi : Integrable f noise) :
    (∀ᵐ y : ℝ, Integrable (fun u => f (y-u)*gaussianPDFReal u 1 y) ρ) ∧
    Integrable (gauged ρ f) ∧ (∫ y, gauged ρ f y) = ρ.real univ*(∫ s, f s ∂noise) := by
  let F := fun w : ℝ × ℝ => f w.2
  have hi' : Integrable F (ρ.prod noise) :=
    (integrable_prod_iff (hm.comp measurable_snd).aestronglyMeasurable).mpr
      ⟨.of_forall fun _ => hi,integrable_const (∫ z, ‖f z‖ ∂noise)⟩
  have hj := (wt_iff measurable_id (hm.comp measurable_snd)).mp hi'
  refine ⟨((integrable_prod_iff' hj.aestronglyMeasurable).mp hj).1,hj.integral_prod_right,?_⟩
  change (∫ y, Transfer.lift ρ id F y) = _
  have hF : Measurable F := hm.comp measurable_snd
  rw [← Transfer.lift_eq measurable_id hF hi',integral_prod _ hi']
  change (∫ _ : ℝ, (∫ z, f z ∂noise) ∂ρ) = _
  rw [integral_const,smul_eq_mul]

def charge (τ ρ ξ : Measure ℝ) (y : ℝ) :=
  ∫ v, ∫ u, max (-interaction τ u v y) 0 ∂ρ ∂ξ

theorem gauge_pair (τ : Measure ℝ)
    (hl : density ρ y ≤ density τ y) (hr : density ξ y ≤ density τ y)
    (ho : 0 < density τ y)
    (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, 0 ≤ g t)
    (hi : Integrable (fun u => f (y-u)*gaussianPDFReal u 1 y) ρ)
    (hj : Integrable (fun v => g (y-v)*gaussianPDFReal v 1 y) ξ)
    (h : ∀ᵐ v ∂ξ, ∀ᵐ u ∂ρ, -poly (y-u) (v-y) ≤ f (y-u)+g (y-v)) :
    charge τ ρ ξ y ≤ gauged ρ f y+gauged ξ g y := by
  let p := density τ y
  have hp : 0 < p := ho
  have ha : 0 ≤ gauged ρ f y := integral_nonneg (fun _ => mul_nonneg (hf _) (gaussianPDFReal_nonneg ..))
  have hb : 0 ≤ gauged ξ g y := integral_nonneg (fun _ => mul_nonneg (hg _) (gaussianPDFReal_nonneg ..))
  have hc : Integrable (fun v => (gauged ρ f y*gaussianPDFReal v 1 y+
      density ρ y*(g (y-v)*gaussianPDFReal v 1 y))/p) ξ :=
    (((section_int ξ y).const_mul _).add (hj.const_mul _)).div_const _
  unfold charge
  refine le_trans (b:=∫ v, (gauged ρ f y*gaussianPDFReal v 1 y+
      density ρ y*(g (y-v)*gaussianPDFReal v 1 y))/p ∂ξ) ?_ ?_
  · apply integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg (fun _ => le_max_right _ _)) hc
    filter_upwards [h] with v hv
    let b := gaussianPDFReal v 1 y
    let k := g (y-v)*b
    have hd : Integrable (fun u => (f (y-u)*gaussianPDFReal u 1 y*b+
      gaussianPDFReal u 1 y*k)/p) ρ :=
      ((hi.mul_const _).add ((section_int ρ y).mul_const _)).div_const _
    refine (integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _) hd ?_).trans_eq ?_
    · filter_upwards [hv] with u hu
      have hz : 0 ≤ b := gaussianPDFReal_nonneg ..
      have hm := gaussianPDFReal_nonneg u 1 y
      change max (-(gaussianPDFReal u 1 y*b/p*poly (y-u) (v-y))) 0 ≤ _
      have hg' := hg (y-v)
      have hf' := hf (y-u)
      unfold k
      apply max_le _ (by positivity)
      rw [← mul_neg,div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hp.le
      linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg hm hz)]
    rw [integral_div,integral_add (hi.mul_const _) ((section_int ρ y).mul_const _),
      integral_mul_const,integral_mul_const]
    rfl
  rw [integral_div,integral_add ((section_int ξ y).const_mul _) (hj.const_mul _),
    integral_const_mul,integral_const_mul,←density,←gauged,div_le_iff₀ hp]
  unfold p
  linarith only [mul_le_mul_of_nonneg_left hr ha,mul_le_mul_of_nonneg_right hl hb]
end

section
variable {ρ ξ : Measure ℝ} [IsFiniteMeasure ρ] [IsFiniteMeasure ξ]
open TableBound

theorem full_charge (τ : Measure ℝ) (hl : ∀ y, density ρ y ≤ density τ y)
    (hr : ∀ y, density ξ y ≤ density τ y) (ho : ∀ y, 0 < density τ y)
    (hf : ∀ t, 0 ≤ f t) (hm : Measurable f) (hi : Integrable f noise)
    (h : ∀ y, ∀ᵐ v ∂ξ, ∀ᵐ u ∂ρ, -poly (y-u) (v-y) ≤ f (y-u)+f (v-y)) :
    (∫ y, charge τ ρ ξ y) ≤ (ρ.real univ+ξ.real univ)*(∫ s, f s ∂noise) := by
  obtain ⟨hj,he⟩ := V11.RMS.mirror hm hi
  obtain ⟨ha,hb,hc⟩ := gauge ρ hm hi
  obtain ⟨hd,hu,hv⟩ := gauge ξ (hm.comp measurable_neg) hj
  change (∫ y, gauged ξ (f ∘ Neg.neg) y) = ξ.real univ*(∫ z, f (-z) ∂noise) at hv
  rw [he] at hv
  rw [add_mul,←hc,←hv,←integral_add hb hu]
  apply integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ =>
    integral_nonneg fun _ => le_max_right _ _) (hb.add hu)
  filter_upwards [ha,hd] with y hy hy'
  exact gauge_pair τ (hl y) (hr y) (ho y) hf (fun t => hf (-t)) hy hy' (by
    simpa only [Function.comp_apply,neg_sub] using h y)

theorem price_max (hf : ∀ t, 0 ≤ f t) (h : -poly x s ≤ f (max x s)) :
    -poly x s ≤ f x+f s := by
  rcases le_total x s with ha|ha
  · rw [max_eq_right ha] at h
    exact h.trans (le_add_of_nonneg_left (hf _))
  rw [max_eq_left ha] at h
  exact h.trans (le_add_of_nonneg_right (hf _))

theorem incident_charge (τ : Measure ℝ) (hl : ∀ y, density ρ y ≤ density τ y)
    (hr : ∀ y, density ξ y ≤ density τ y) (ho : ∀ y, 0 < density τ y)
    (hg : 4.2 ≤ G)
    (h : ∀ᵐ v ∂ξ, ∀ᵐ u ∂ρ, 4.2 ≤ v-u ∧ v-u ∈ Icc (G-1) (G+1)) :
    (∫ y, charge τ ρ ξ y)/0.08 ≤
      (G+1)*(ρ.real univ+ξ.real univ)/0.08*((G-1.26)+2/(G-1.26))*bell (G-1.26) := by
  let f := (Ici (G-1.26)).indicator (fun x => (G+1)*(1+x^2))
  have hp : 0 < G := by linarith
  have hf : ∀ t, 0 ≤ f t := indicator_nonneg (fun _ _ => by positivity)
  have hm : Measurable f := Measurable.indicator (by fun_prop) measurableSet_Ici
  have hi : Integrable f noise :=
    (((integrable_const 1).add (noise_int 2)).const_mul _).indicator measurableSet_Ici
  have he (y : ℝ) : ∀ᵐ v ∂ξ, ∀ᵐ u ∂ρ, -poly (y-u) (v-y) ≤ f (y-u)+f (v-y) := by
    filter_upwards [h] with v hv
    filter_upwards [hv] with u hu
    apply price_max hf
    have hx : 4.2 ≤ y-u+(v-y) := by linarith only [hu.1]
    rcases lt_or_ge ((y-u)*(v-y)) 1 with hj|hj
    · obtain ⟨_,ha,hb⟩ := negative_local (G:=G) hx (by linarith only [hu.2.1])
        (by linarith only [hu.2.2]) hj
      unfold f
      rw [indicator_of_mem (mem_Ici.mpr ha)]
      exact (neg_le_abs _).trans hb
    have hs : 0 ≤ poly (y-u) (v-y) := mul_nonneg (by linarith only [hx]) (sub_nonneg.mpr hj)
    exact (neg_nonpos.mpr hs).trans (hf _)
  have hh := full_charge τ hl hr ho hf hm hi he
  unfold f at hh
  rw [integral_indicator measurableSet_Ici,integral_const_mul] at hh
  have hu := negative_tail (show 0 < G-1.26 by linarith)
  have hm' : 0 ≤ (ρ.real univ+ξ.real univ)*(G+1) :=
    mul_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg) (by positivity)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  linarith only [hh,mul_le_mul_of_nonneg_left hu hm']
end

section
variable {ρ ξ : Measure ℝ} [IsFiniteMeasure ρ] [IsFiniteMeasure ξ]
open TableBound

theorem poles_charge (τ : Measure ℝ) (hl : ∀ y, density ρ y ≤ density τ y)
    (hr : ∀ y, density ξ y ≤ density τ y) (ho : ∀ y, 0 < density τ y)
    (hr0 : 0 ≤ r) (hr1 : 1 ≤ r*(D-r)) (hd : r ≤ D)
    (h : ∀ᵐ v ∂ξ, ∀ᵐ u ∂ρ, D ≤ v-u) :
    (∫ y, charge τ ρ ξ y)/0.08 ≤
      25*((D-r)^2+3)*bell (D-r)*(ρ.real univ+ξ.real univ) := by
  let f := (Ici (D-r)).indicator (fun x => 2*x*(1+x^2))
  have hf : ∀ t, 0 ≤ f t := indicator_nonneg fun x hx => by
    have hx' : 0 ≤ x := (sub_nonneg.mpr hd).trans hx
    positivity
  have hm : Measurable f := Measurable.indicator (by fun_prop) measurableSet_Ici
  have hi : Integrable f noise := by
    unfold f
    rw [show (fun x : ℝ => 2*x*(1+x^2))=(fun x => 2*(x+x^3)) by ext x;ring]
    exact ((Remote.centered_noise.1.add (noise_int 3)).const_mul _).indicator measurableSet_Ici
  have he (y : ℝ) : ∀ᵐ v ∂ξ, ∀ᵐ u ∂ρ, -poly (y-u) (v-y) ≤ f (y-u)+f (v-y) := by
    filter_upwards [h] with v hv
    filter_upwards [hv] with u hu
    apply price_max hf
    have hx : D ≤ y-u+(v-y) := by linarith only [hu]
    have hz := hr0.trans (hd.trans hx)
    rcases lt_or_ge ((y-u)*(v-y)) 1 with hj|hj
    · have hh := bottleneck hr0 hx hr1 hj
      have hp : D-r ≤ max (y-u) (v-y) := by linarith only [hh,hx,min_add_max (y-u) (v-y)]
      unfold f
      rw [indicator_of_mem (mem_Ici.mpr hp)]
      exact (neg_le_abs _).trans ((negative_poly hz hj.le).trans (mul_le_mul_of_nonneg_right
        (by linarith only [le_max_left (y-u) (v-y),le_max_right (y-u) (v-y)]) (by positivity)))
    have hs : 0 ≤ poly (y-u) (v-y) := mul_nonneg hz (sub_nonneg.mpr hj)
    exact (neg_nonpos.mpr hs).trans (hf _)
  have hh := full_charge τ hl hr ho hf hm hi he
  unfold f at hh
  rw [integral_indicator measurableSet_Ici] at hh
  refine (div_le_div_of_nonneg_right hh (by norm_num : 0 ≤ (0.08:ℝ))).trans_eq ?_
  rw [mul_div_assoc,negative_remote_tail,mul_comm]

theorem remote_charge (τ : Measure ℝ) (hl : ∀ y, density ρ y ≤ density τ y)
    (hr : ∀ y, density ξ y ≤ density τ y) (ho : ∀ y, 0 < density τ y)
    (hd : 8.4 ≤ D)
    (h : ∀ᵐ v ∂ξ, ∀ᵐ u ∂ρ, D ≤ v-u) :
    (∫ y, charge τ ρ ξ y)/0.08 ≤
      25*((D-0.131)^2+3)*bell (D-0.131)*(ρ.real univ+ξ.real univ) :=
  poles_charge τ hl hr ho (by norm_num) (by linarith) (by linarith) h
end
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentMiddle.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def margin (G : ℝ) := 0.5+1.01/(G-1.4)

theorem margin_size (hg : 4.2 ≤ G) :
    0.5 < margin G ∧ margin G+0.5 < 1.451 ∧ 1 < (margin G-0.5)*(G-margin G-0.5) := by
  have h0 : 2.8 ≤ G-1.4 := by linarith
  have hp : 0 < G-1.4 := by linarith
  have hu : 1.01/(G-1.4) ≤ 0.4 := by rw [div_le_iff₀ hp]; linarith
  have hl : 0 < 1.01/(G-1.4) := by positivity
  have he := div_mul_cancel₀ (1.01:ℝ) hp.ne'
  unfold margin
  exact ⟨by linarith,by linarith,by linarith only [he,mul_nonneg hl.le (sub_nonneg.mpr hu)]⟩

theorem margin_middle (hg : 4.2 ≤ G) (hz : margin G ≤ z) (ht : margin G ≤ G-z)
    (hx : z-0.5 ≤ x) (hs : G-z-0.5 ≤ s) :
    0 < x ∧ 0 < s ∧ 1 < x*s ∧ 0 < poly x s := by
  obtain ⟨hl,_,hm⟩ := margin_size hg
  have hp : 0 < x := by linarith
  have hq : 0 < s := by linarith
  have he : 1 < (z-0.5)*(G-z-0.5) := by
    linarith only [hm,mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr ht)]
  have hj := he.trans_le (mul_le_mul hx hs (by linarith) hp.le)
  exact ⟨hp,hq,hj,mul_pos (add_pos hp hq) (sub_pos.mpr hj)⟩

theorem poly_monotone (hx : 0 < x) (hs : 0 < s) (hu : x ≤ u) (hv : s ≤ v) (hp : 1 ≤ x*s) :
    poly x s ≤ poly u v := by
  unfold poly
  exact mul_le_mul (add_le_add hu hv)
    (sub_le_sub (mul_le_mul hu hv hs.le (hx.le.trans hu)) le_rfl) (sub_nonneg.mpr hp)
    (add_nonneg (hx.le.trans hu) (hs.le.trans hv))

theorem outer_positive (hg : 4.2 ≤ G) (hz : z < margin G)
    (hx : x ≤ z+0.5) (hs : G-z-0.5 ≤ s) (hu : x+s ≤ G+1)
    (hp : 1 ≤ x*s) : poly x s ≤ (G+1)*1.451*s := by
  have ha := (margin_size hg).2.1
  have hy : 0 < s := by linarith only [ha,hg,hz,hs]
  rw [poly,mul_assoc (G+1)]
  exact mul_le_mul hu (by linarith only [mul_le_mul_of_nonneg_right (show x ≤ 1.451 by linarith) hy.le]) (sub_nonneg.mpr hp) (by linarith)

theorem harmonic_mono (ha : 0 < a) (hb : 0 < b) (hu : a ≤ u) (hv : b ≤ v) :
    a*b/(a+b) ≤ u*v/(u+v) := by
  have hp := ha.trans_le hu
  have hq := hb.trans_le hv
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (mul_nonneg ha.le hp.le) (sub_nonneg.mpr hv),
    mul_nonneg (mul_nonneg hb.le hq.le) (sub_nonneg.mpr hu)]

theorem masses_mono (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B)
    (hu : a ≤ u) (hv : b ≤ v) : a*b/(a*A+b*B) ≤ u*v/(u*A+v*B) := by
  have hp := ha.trans_le hu
  have hq := hb.trans_le hv
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg ha.le hp.le) hA.le) (sub_nonneg.mpr hv),
    mul_nonneg (mul_nonneg (mul_nonneg hb.le hq.le) hB.le) (sub_nonneg.mpr hu)]


theorem signed_bracket {PH NH PL NL z a b m n RH RL : ℝ} (hn : 0 ≤ NL)
    (hneg : NH ≤ M) (hact : n ≤ M)
    (hmid : PL ≤ m+U)
    (hl : m-n-RL ≤ z) (hu : z ≤ PH+RH)
    (ha : a = PL-NL) (hb : b = PH-NH) :
    a-U-M-RL ≤ z ∧ z ≤ b+M+RH := by
  constructor <;> linarith
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentPosterior.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

variable {ρ ξ τ : Measure ℝ} [IsFiniteMeasure ρ] [IsFiniteMeasure ξ] [IsFiniteMeasure τ]

def bayes (ρ : Measure ℝ) (y : ℝ) (f : ℝ → ℝ) :=
  (∫ u, f u*gaussianPDFReal u 1 y ∂ρ) / density ρ y
def posteriorPoly (ρ ξ : Measure ℝ) (y : ℝ) :=
  bayes ξ y (fun v => bayes ρ y (fun u => poly (y-u) (v-y)))

theorem denom_nonneg (ρ : Measure ℝ) (y : ℝ) : 0 ≤ density ρ y :=
  integral_nonneg fun _ => gaussianPDFReal_nonneg ..

theorem denom_add (ρ τ : Measure ℝ) [IsFiniteMeasure ρ] [IsFiniteMeasure τ] (y : ℝ) :
    density (ρ+τ) y = density ρ y+density τ y :=
  integral_add_measure (section_int ρ y) (section_int τ y)

omit [IsFiniteMeasure ρ] in
theorem bayes_mono (h : ∀ᵐ u ∂ρ, f u ≤ g u)
    (hi : Integrable (fun u => f u*gaussianPDFReal u 1 y) ρ)
    (hj : Integrable (fun u => g u*gaussianPDFReal u 1 y) ρ) :
    bayes ρ y f ≤ bayes ρ y g := by
  apply div_le_div_of_nonneg_right _ (denom_nonneg ρ _)
  exact integral_mono_ae hi hj (h.mono fun _ hu =>
    mul_le_mul_of_nonneg_right hu (gaussianPDFReal_nonneg ..))

theorem bayes_extend (hd : 0 < density ρ y)
    (hi : Integrable (fun u => f u*gaussianPDFReal u 1 y) ρ)
    (hj : Integrable (fun u => f u*gaussianPDFReal u 1 y) τ)
    (h : ∀ᵐ t ∂τ, ∀ᵐ u ∂ρ, f u ≤ f t) :
    bayes ρ y f ≤ bayes (ρ+τ) y f := by
  have ht (t : ℝ) (hh : ∀ᵐ u ∂ρ, f u ≤ f t) : bayes ρ y f ≤ f t := by
    have hc : bayes ρ y (fun _ => f t) = f t := by
      rw [bayes,integral_const_mul]
      exact mul_div_cancel_right₀ _ hd.ne'
    exact (bayes_mono hh hi ((section_int ρ y).const_mul _)).trans_eq hc
  have hs : bayes ρ y f*density τ y ≤ (∫ t, f t * gaussianPDFReal t 1 y ∂τ) := by
    rw [density,←integral_const_mul]
    apply integral_mono_ae ((section_int τ y).const_mul _) hj
    filter_upwards [h] with t hh using mul_le_mul_of_nonneg_right (ht t hh) (gaussianPDFReal_nonneg ..)
  have he : bayes ρ y f*density ρ y = (∫ u, f u * gaussianPDFReal u 1 y ∂ρ) :=
    div_mul_cancel₀ _ hd.ne'
  unfold bayes at *
  rw [integral_add_measure hi hj,denom_add,le_div_iff₀ (add_pos_of_pos_of_nonneg hd
    (denom_nonneg _ _)),mul_add,he]
  exact add_le_add le_rfl hs

theorem poly_inner (y v u : ℝ) :
    poly (y-u) (v-y)*gaussianPDFReal u 1 y =
    secondKernel y u*(v-y)-firstKernel y u*((v-y)^2-1) := by
  unfold firstKernel secondKernel poly
  ring

theorem poly_inner_int (ρ : Measure ℝ) [IsFiniteMeasure ρ] (y v : ℝ) :
    Integrable (fun u => poly (y-u) (v-y)*gaussianPDFReal u 1 y) ρ := by
  simp_rw [poly_inner]
  exact ((second_int ρ y).mul_const _).sub ((first_int ρ y).mul_const _)

theorem poly_outer (ρ : Measure ℝ) [IsFiniteMeasure ρ] (y v : ℝ) :
    bayes ρ y (fun u => poly (y-u) (v-y))*gaussianPDFReal v 1 y =
    ((∫ u, secondKernel y u ∂ρ)*firstKernel y v-(∫ u, firstKernel y u ∂ρ)*secondKernel y v) /
      density ρ y := by
  unfold bayes
  simp_rw [poly_inner]
  rw [integral_sub ((second_int ρ y).mul_const _) ((first_int ρ y).mul_const _),
    integral_mul_const,integral_mul_const]
  unfold firstKernel secondKernel
  ring

theorem poly_outer_int (ρ ξ : Measure ℝ) [IsFiniteMeasure ρ] [IsFiniteMeasure ξ] (y : ℝ) :
    Integrable (fun v => bayes ρ y (fun u => poly (y-u) (v-y))*gaussianPDFReal v 1 y) ξ := by
  simp_rw [poly_outer]
  exact (((first_int ξ y).const_mul _).sub ((second_int ξ y).const_mul _)).div_const _

theorem posterior_formula (hl : 0 < density ρ y) (hr : 0 < density ξ y) :
    pairSum (ρ+ξ) ρ ξ y =
      density ρ y*density ξ y/(density ρ y+density ξ y)*posteriorPoly ρ ξ y := by
  unfold pairSum activity posteriorPoly
  rw [wronskian,denom_add,bayes]
  simp_rw [poly_outer]
  rw [integral_div,integral_sub ((first_int ξ y).const_mul _) ((second_int ξ y).const_mul _),
    integral_const_mul, integral_const_mul, (first_deriv ρ y).deriv,(first_deriv ξ y).deriv,
    (second_deriv ρ y).deriv,(second_deriv ξ y).deriv]
  field_simp
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentExtension.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

variable {ρ ξ τ ζ : Measure ℝ} [IsFiniteMeasure ρ] [IsFiniteMeasure ξ] [IsFiniteMeasure τ]
    [IsFiniteMeasure ζ]

theorem policy_middle (hg : 4.2 ≤ G) (hz : margin G ≤ y) (ht : margin G ≤ G-y)
    (hu : u ≤ 0.5) (hv : G-0.5 ≤ v) :
    0 < y-u ∧ 0 < v-y ∧ 1 < (y-u)*(v-y) ∧ 0 < poly (y-u) (v-y) :=
  margin_middle hg hz ht (by linarith) (by linarith)

omit [IsFiniteMeasure ρ] [IsFiniteMeasure ξ] in
theorem posterior_middle (hg : 4.2 ≤ G) (hz : margin G ≤ y) (ht : margin G ≤ G-y)
    (hl : ∀ᵐ u ∂ρ, u ≤ 0.5) (hr : ∀ᵐ v ∂ξ, G-0.5 ≤ v) :
    0 ≤ posteriorPoly ρ ξ y := by
  apply div_nonneg _ (denom_nonneg ξ _)
  apply integral_nonneg_of_ae
  filter_upwards [hr] with v hv
  apply mul_nonneg _ (gaussianPDFReal_nonneg ..)
  apply div_nonneg _ (denom_nonneg ρ _)
  apply integral_nonneg_of_ae
  filter_upwards [hl] with u hu using
    mul_nonneg (policy_middle hg hz ht hu hv).2.2.2.le (gaussianPDFReal_nonneg ..)

theorem posterior_far_left (hg : 4.2 ≤ G) (hz : margin G ≤ y) (ht : margin G ≤ G-y)
    (hd : 0 < density ρ y) (hl : ∀ᵐ u ∂ρ, u ≤ 0.5) (hr : ∀ᵐ v ∂ξ, G-0.5 ≤ v)
    (h : ∀ᵐ t ∂τ, ∀ᵐ u ∂ρ, t ≤ u) :
    posteriorPoly ρ ξ y ≤ posteriorPoly (ρ+τ) ξ y := by
  apply bayes_mono _ (poly_outer_int _ _ _) (poly_outer_int _ _ _)
  filter_upwards [hr] with v hv
  apply bayes_extend hd (poly_inner_int _ _ _) (poly_inner_int _ _ _)
  filter_upwards [h] with t ht'
  filter_upwards [ht',hl] with u hu hl'
  obtain ⟨ha,hb,hc,_⟩ := policy_middle hg hz ht hl' hv
  exact poly_monotone ha hb (by linarith) le_rfl hc.le

theorem posterior_far_right (hg : 4.2 ≤ G) (hz : margin G ≤ y) (ht : margin G ≤ G-y)
    (hd : 0 < density ξ y) (hl : ∀ᵐ u ∂ρ, u ≤ 0.5) (hr : ∀ᵐ v ∂ξ, G-0.5 ≤ v)
    (h : ∀ᵐ t ∂ζ, ∀ᵐ v ∂ξ, v ≤ t) :
    posteriorPoly ρ ξ y ≤ posteriorPoly ρ (ξ+ζ) y := by
  apply bayes_extend hd (poly_outer_int _ _ _) (poly_outer_int _ _ _)
  filter_upwards [h] with t ht'
  filter_upwards [ht',hr] with v hv hr'
  apply bayes_mono _ (poly_inner_int _ _ _) (poly_inner_int _ _ _)
  filter_upwards [hl] with u hu
  obtain ⟨ha,hb,hc,_⟩ := policy_middle hg hz ht hu hr'
  exact poly_monotone ha hb le_rfl (by linarith) hc.le

theorem middle_increase (hg : 4.2 ≤ G) (hz : margin G ≤ y) (ht : margin G ≤ G-y)
    (ha : 0 < density ρ y) (hb : 0 < density ξ y)
    (hl : ∀ᵐ u ∂ρ, u ≤ 0.5) (hr : ∀ᵐ v ∂ξ, G-0.5 ≤ v)
    (hf : ∀ᵐ u ∂τ, u ≤ 0.5)
    (he : ∀ᵐ t ∂τ, ∀ᵐ u ∂ρ, t ≤ u) (hk : ∀ᵐ t ∂ζ, ∀ᵐ v ∂ξ, v ≤ t) :
    pairSum (ρ+ξ) ρ ξ y ≤ pairSum (ρ+τ+(ξ+ζ)) (ρ+τ) (ξ+ζ) y := by
  have hl' : ∀ᵐ u ∂(ρ+τ), u ≤ 0.5 := by
    rw [ae_iff,Measure.add_apply,ae_iff.mp hl,ae_iff.mp hf,add_zero]
  have hh := (posterior_far_left hg hz ht ha hl hr he).trans
    (posterior_far_right hg hz ht hb hl' hr hk)
  have hu : density ρ y ≤ density (ρ+τ) y :=
    (le_add_of_nonneg_right (denom_nonneg _ _)).trans_eq (denom_add _ _ _).symm
  have hv : density ξ y ≤ density (ξ+ζ) y :=
    (le_add_of_nonneg_right (denom_nonneg _ _)).trans_eq (denom_add _ _ _).symm
  have hp := ha.trans_le hu
  have hq := hb.trans_le hv
  rw [posterior_formula ha hb,posterior_formula hp hq]
  exact mul_le_mul (harmonic_mono ha hb hu hv) hh (posterior_middle hg hz ht hl hr) (by positivity)
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentAnalytic.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open TableBound
def enclosed (μ : Measure ℝ) (m : ℝ) := ∀ᵐ u ∂μ, |u-m| ≤ 13.1/2
def signalBox (m : ℝ) := Icc (m-13.1/2) (m+13.1/2)

omit [IsProbabilityMeasure μ] in
theorem enclosed.mem (h : enclosed μ m) : ∀ᵐ u ∂μ, u ∈ signalBox m := by
  filter_upwards [h] with u hu
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  exact ⟨by linarith,by linarith⟩

omit [IsProbabilityMeasure μ] in
theorem enclosed.prod (h : enclosed μ m) (k : enclosed ν m) :
    ∀ᵐ w ∂μ.prod ν, w ∈ signalBox m ×ˢ signalBox m := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
  filter_upwards [h.mem] with u hu
  filter_upwards [k.mem] with v hv using ⟨hu,hv⟩

theorem compact_int {E F : Type} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] [NormedAddCommGroup F] {ρ : Measure E} [IsFiniteMeasure ρ]
    {s : Set E} {f : E → F} (hs : IsCompact s) (h : ∀ᵐ x ∂ρ, x ∈ s)
    (hf : Continuous f) : Integrable f ρ := by
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const M).mono' hf.aestronglyMeasurable (h.mono hM)

theorem enclosed.int (h : enclosed μ m) {f : ℝ → ℂ} (hf : Continuous f) :
    Integrable f μ := compact_int isCompact_Icc h.mem hf

theorem enclosed.int_real (h : enclosed μ m) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f μ := compact_int isCompact_Icc h.mem hf

def complexH (z : ℂ) (u v : ℝ) := (↑v-↑u)*((z-↑u)*(↑v-z)-1)
def pairKernel (z : ℂ) (w : ℝ × ℝ) :=
  complexW z w.1 * complexW z w.2 * complexH z w.1 w.2
def pairKernelD (z : ℂ) (w : ℝ × ℝ) :=
  complexW z w.1 * complexW z w.2 *
    ((w.1-z+(w.2-z))*complexH z w.1 w.2+((w.2:ℂ)-w.1)*(w.2-z-(z-w.1)))

theorem pair_deriv (z : ℂ) (w : ℝ × ℝ) :
    HasDerivAt (fun t => pairKernel t w) (pairKernelD z w) z := by
  have hd (u : ℝ) : HasDerivAt (fun t => complexW t u) ((↑u-z)*complexW z u) z := by
    unfold complexW
    convert (((((hasDerivAt_id' z).const_sub (u:ℂ)).pow 2).neg).div_const 2).cexp using 1
    try any_goals (funext _; rfl)
    try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
    ring
  have he := ((((hasDerivAt_id' z).sub_const (w.1:ℂ)).mul
    ((hasDerivAt_id' z).const_sub (w.2:ℂ))).sub_const 1).const_mul ((w.2:ℂ)-w.1)
  unfold pairKernel pairKernelD complexH
  convert ((hd w.1).mul (hd w.2)).mul he using 1
  try any_goals (funext _; rfl)
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  ring

theorem pair_int (h : enclosed μ m) (k : enclosed ν m) (z : ℂ) :
    Integrable (pairKernel z) (μ.prod ν) :=
  compact_int (isCompact_Icc.prod isCompact_Icc) (h.prod k) (by
    unfold pairKernel complexW complexH
    fun_prop)

def complexNum (μ ν : Measure ℝ) (z : ℂ) := ∫ w, pairKernel z w ∂μ.prod ν

theorem pair_entire (h : enclosed μ m) (k : enclosed ν m) :
    Differentiable ℂ (complexNum μ ν) := by
  intro z
  have hs : IsCompact (Metric.closedBall z 1 ×ˢ (signalBox m ×ˢ signalBox m)) :=
    (isCompact_closedBall z 1).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn
    (f:=fun p => pairKernelD p.1 p.2) (by
      apply Continuous.continuousOn
      unfold pairKernelD complexW complexH
      fun_prop)
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ.prod ν)
    (F:=pairKernel) (F':=pairKernelD)
    (Metric.ball_mem_nhds _ (show (0:ℝ) < 1 by norm_num))
    (.of_forall fun w => (pair_int h k w).aestronglyMeasurable) (pair_int h k z)
    (by apply Continuous.aestronglyMeasurable; unfold pairKernelD complexW complexH; fun_prop)
    ((h.prod k).mono fun w hw t ht => hM (t,w) ⟨Metric.mem_closedBall.mpr ht.le,hw⟩)
    (integrable_const M)
    (.of_forall fun w t _ => pair_deriv t w)
  exact hh.2.differentiableAt
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentDenominator.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def weightSum (μ : Measure ℝ) (z : ℂ) := ∫ u, ‖complexW z u‖ ∂μ
def complexDen (μ ν : Measure ℝ) (b j : ℝ) (z : ℂ) :=
  (b:ℂ)*complexZ μ z + (j:ℂ)*complexZ ν z
def complexForce (μ ν : Measure ℝ) (b j : ℝ) (z : ℂ) :=
  (↑(unitFactor*b*j/0.08):ℂ) * complexNum μ ν z / complexDen μ ν b j z

theorem weightSum_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℂ) :
    0 < weightSum μ z := by
  unfold weightSum
  simp_rw [complexW_norm]
  rw [integral_mul_const]
  exact mul_pos (Zpos μ _) (Real.exp_pos _)

theorem weight_angle (h : enclosed μ m) {z : ℂ} (hz : |z.im| ≤ 0.2) :
    0.25*weightSum μ z ≤ ‖complexW z m‖ * (∫ u, relativeKernel m u z ∂μ).re ∧
      complexZ μ z = complexW z m * (∫ u, relativeKernel m u z ∂μ) := by
  have hi : Integrable (fun u => relativeKernel m u z) μ :=
    h.int (by unfold relativeKernel relativePhase; fun_prop)
  have he (u : ℝ) : complexW z u = complexW z m * relativeKernel m u z := by
    unfold complexW
    rw [sub_sq_comm (u:ℂ) z,sub_sq_comm (m:ℂ) z]
    exact relative_split _ _ _
  constructor
  · have e : (∫ u, (relativeKernel m u z).re ∂μ) = (∫ u, relativeKernel m u z ∂μ).re :=
      integral_re hi
    unfold weightSum
    have hh (u : ℝ) := congrArg norm (he u)
    simp only [norm_mul] at hh
    rw [integral_congr_ae (.of_forall hh)]
    rw [integral_const_mul,mul_left_comm, ←e]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [←integral_const_mul]
    apply integral_mono_ae (hi.norm.const_mul _) hi.re
    filter_upwards [h] with u hu using relative_sector hu hz
  unfold complexZ
  rw [integral_congr_ae (.of_forall he)]
  rw [integral_const_mul]

theorem den_angle (h : enclosed μ m) (k : enclosed ν m)
    (hb : 0 < b) (hj : 0 < j) {z : ℂ} (hz : |z.im| ≤ 0.2) :
    0.25*(b*weightSum μ z+j*weightSum ν z) ≤ ‖complexDen μ ν b j z‖ := by
  obtain ⟨ha,he⟩ := weight_angle h hz
  obtain ⟨hc,hf⟩ := weight_angle k hz
  let A := (b:ℂ)*(∫ u, relativeKernel m u z ∂μ)+(j:ℂ)*(∫ u, relativeKernel m u z ∂ν)
  have hh : complexDen μ ν b j z = complexW z m * A := by
    unfold complexDen A
    rw [he,hf];ring
  rw [hh,norm_mul]
  refine le_trans (b:=‖complexW z m‖*A.re) ?_
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Complex.abs_re_le_norm _)) (norm_nonneg _))
  unfold A
  simp only [Complex.add_re,Complex.mul_re, Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  linarith only [mul_le_mul_of_nonneg_left ha hb.le,mul_le_mul_of_nonneg_left hc hj.le]

theorem den_left (h : enclosed μ m) (k : enclosed ν m)
    (hb : 0 < b) (hj : 0 < j) {z : ℂ} (hz : |z.im| ≤ 0.2) :
    0.25*(b*weightSum μ z) ≤ ‖complexDen μ ν b j z‖ :=
  le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_pos hj (weightSum_pos ν _)).le) (by norm_num)) (den_angle h k hb hj hz)

theorem den_pos (h : enclosed μ m) (k : enclosed ν m)
    (hb : 0 < b) (hj : 0 < j) {z : ℂ} (hz : |z.im| ≤ 0.2) :
    0 < ‖complexDen μ ν b j z‖ :=
  lt_of_lt_of_le (mul_pos (by norm_num) (mul_pos hb (weightSum_pos μ _))) (den_left h k hb hj hz)

theorem force_analytic (h : enclosed μ m) (k : enclosed ν m)
    (hb : 0 < b) (hj : 0 < j) {z : ℂ} (hz : |z.im| ≤ 0.2) :
    AnalyticAt ℂ (complexForce μ ν b j) z := by
  have hn := (pair_entire h k).analyticAt z
  have hd : Differentiable ℂ (complexDen μ ν b j) :=
    ((complexZ_entire μ).const_mul (b:ℂ)).add ((complexZ_entire ν).const_mul (j:ℂ))
  exact (analyticAt_const.mul hn).div (hd.analyticAt z) (norm_pos_iff.mp (den_pos h k hb hj hz))
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentEdge.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open TableBound
def edgePrice (s : ℝ) := (16+2*|s|)^3

theorem edge_nonneg (s : ℝ) : 0 ≤ edgePrice s := by unfold edgePrice; positivity

theorem edge_int : Integrable edgePrice noise := by
  apply (((integrable_const (1:ℝ)).add (noise_int 4)).const_mul (18^3)).mono'
    (by apply Continuous.aestronglyMeasurable;unfold edgePrice; fun_prop)
  filter_upwards with s
  rw [Real.norm_eq_abs,abs_of_nonneg (edge_nonneg _)]
  exact edge_upper s

theorem edge_poly (hu : |u-m| ≤ 13.1/2) (hv : |v-m| ≤ 13.1/2)
    {z : ℂ} (hz : |z.im| ≤ 0.2) :
    ‖complexH z u v‖ ≤ edgePrice (z.re-v) := by
  let R := 16+2*|z.re-v|
  have hs := abs_sub_le v m u
  rw [abs_sub_comm m u] at hs
  have hh : ‖(v:ℂ)-u‖ ≤ 13.1 := by
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    linarith only [hu,hv,hs]
  have hb : ‖(v:ℂ)-z‖ ≤ |z.re-v|+0.2 := by
    rw [norm_sub_rev]
    have he := Complex.norm_le_abs_re_add_abs_im (z-(v:ℂ))
    simp only [Complex.sub_re, Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im, sub_zero] at he
    linarith only [he,hz]
  have ha : ‖z-u‖ ≤ |z.re-v|+13.3 := by
    have he := dist_triangle z (v:ℂ) (u:ℂ)
    simp only [dist_eq_norm] at he
    rw [norm_sub_rev z (v:ℂ)] at he
    linarith only [he,hb,hh]
  have hR : 13.1 ≤ R := by unfold R; linarith only [abs_nonneg (z.re-v)]
  rw [complexH,norm_mul,edgePrice,pow_succ]
  rw [mul_comm]
  apply mul_le_mul _ (hh.trans hR) (norm_nonneg _) (by positivity)
  have he := norm_sub_le ((z-u)*(v-z)) (1:ℂ)
  rw [norm_one,norm_mul] at he
  refine he.trans ((add_le_add_left (mul_le_mul ha hb (norm_nonneg _) (by positivity)) 1).trans ?_)
  nlinarith only [abs_nonneg (z.re-v),sq_nonneg |z.re-v|]

theorem edge_num (h : enclosed μ m) (k : enclosed ν m)
    {z : ℂ} (hz : |z.im| ≤ 0.2) :
    ‖complexNum μ ν z‖ ≤ weightSum μ z * (∫ v, ‖complexW z v‖ * edgePrice (z.re-v) ∂ν) := by
  have hi := (h.int (f:=complexW z) (by unfold complexW; fun_prop)).norm
  have hj := k.int_real (f:=fun v => ‖complexW z v‖ * edgePrice (z.re-v))
    (by unfold complexW edgePrice; fun_prop)
  unfold weightSum
  rw [←integral_prod_mul]
  apply norm_integral_le_of_norm_le (hi.mul_prod hj)
  filter_upwards [h.prod k] with w hw
  have ha := hw.1
  have hb := hw.2
  have hu : |w.1-m| ≤ 13.1/2 := abs_le.mpr ⟨by linarith only [ha.1],by linarith only [ha.2]⟩
  have hv : |w.2-m| ≤ 13.1/2 := abs_le.mpr ⟨by linarith only [hb.1],by linarith only [hb.2]⟩
  change ‖complexW z w.1 * complexW z w.2 * complexH z w.1 w.2‖ ≤
    ‖complexW z w.1‖ * (‖complexW z w.2‖ * edgePrice (z.re-w.2))
  rw [norm_mul,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (edge_poly hu hv hz)
    (norm_nonneg _)) (norm_nonneg _)

theorem edge_convert (ν : Measure ℝ) (z : ℂ) :
    unitFactor * (∫ v, ‖complexW z v‖ * edgePrice (z.re-v) ∂ν) =
      exp (z.im^2/2)*gauged ν edgePrice z.re := by
  unfold gauged
  rw [←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  rw [complexW_norm,normalize];ring

theorem edge_force (h : enclosed μ m) (k : enclosed ν m)
    (hb : 0 < b) (hj : 0 < j) {z : ℂ} (hz : |z.im| ≤ 0.2) :
    ‖complexForce μ ν b j z‖ ≤
      4*exp (z.im^2/2)/0.08*j*gauged ν edgePrice z.re := by
  have ha := norm_pos
  unfold complexForce
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have hn := mul_le_mul_of_nonneg_left (edge_num h k hz)
    (show 0 ≤ unitFactor * b * j / 0.08 by positivity)
  apply le_trans (div_le_div₀ ((show 0 ≤ unitFactor*b*j/0.08*‖complexNum μ ν z‖ by positivity).trans hn)
    hn (mul_pos (by norm_num) (mul_pos hb (weightSum_pos μ _))) (den_left h k hb hj hz))
  have hw := weightSum_pos μ z
  rw [show 4*exp (z.im^2/2)/0.08*j*gauged ν edgePrice z.re =
    4*j/0.08*(exp (z.im^2/2)*gauged ν edgePrice z.re) by ring,←edge_convert]
  apply le_of_eq
  field_simp
  ring
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentDiscrete.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open TableBound Local.Low

def decayGrid (n : ℤ) := (0.9:ℝ)^n.natAbs

theorem decay_sum : Summable decayGrid ∧ (∑' j, decayGrid j) = 19 := by
  have hh := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 0.9)
    (by norm_num : (0.9:ℝ) < 1)
  have hs : Summable decayGrid := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    simp only [decayGrid,Int.natAbs_neg,Int.natAbs_natCast]
    exact ⟨hh,hh⟩
  obtain ⟨h1,h2⟩ := summable_int_iff_summable_nat_and_neg.mp hs
  refine ⟨hs,?_⟩
  rw [Summable.tsum_of_nat_of_neg h1 h2]
  simp only [decayGrid,Int.natAbs_neg,Int.natAbs_natCast,Int.natAbs_zero,pow_zero,
    tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 0.9) (by norm_num : (0.9:ℝ) < 1)]
  norm_num

theorem decay_translate (k : ℤ) : HasSum (fun n => decayGrid (n-k)) 19 := by
  have hh : HasSum decayGrid 19 := decay_sum.2 ▸ decay_sum.1.hasSum
  exact (Equiv.addRight (-k)).hasSum_iff.mpr hh

theorem decay_price (hs : 13.48 ≤ |s|) :
    edgePrice s ≤ 43^3*exp (|s|-13.48) := by
  have hh : 16+2*|s| ≤ 43*exp ((|s|-13.48)/3) := by
    linarith only [hs,Real.add_one_le_exp ((|s|-13.48)/3)]
  have he := pow_le_pow_left₀ (by positivity) hh 3
  rw [mul_pow,←Real.exp_nat_mul,show ((3:ℕ):ℝ)*((|s|-13.48)/3)=|s|-13.48 by norm_num;ring] at he
  exact he

theorem decay_exponent (k : ℤ) (hs : 13.48+|(k:ℝ)|/50 ≤ |s|) :
    exp (|s|-13.48+ -s^2/2) ≤ ((2.7:ℝ)^90)⁻¹ * decayGrid k := by
  have he : |s|-13.48+ -s^2/2 ≤ -90+|(k:ℝ)| *(-0.24) := by
    have hh := sq_nonneg (|s|-13)
    rw [sub_sq,sq_abs] at hh
    linarith only [hh,hs]
  refine le_trans (Real.exp_le_exp.mpr he) ?_
  rw [Real.exp_add,Real.exp_neg,←Int.cast_abs,← Nat.cast_natAbs,Real.exp_nat_mul]
  have hx : exp (-0.24) ≤ 0.9 := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp 0.24]
  exact mul_le_mul (inv_anti₀ (by positivity) (exp_lower_nat 90 (by norm_num)))
    (pow_le_pow_left₀ (Real.exp_pos _).le hx _) (by positivity) (by positivity)

theorem decay_density (k : ℤ) (hs : 13.48+|(k:ℝ)|/50 ≤ |x-u|) :
    edgePrice (x-u)*gaussianPDFReal u 1 x ≤
    43^3*((2.7:ℝ)^90)⁻¹ * decayGrid k := by
  have hp : gaussianPDFReal u 1 x ≤ exp (-(x-u)^2/2) := by
    rw [normalize,Wits.Gaussian.W,sub_sq_comm]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (by linarith only [GridBound.unit_upper])
  refine le_trans (mul_le_mul (decay_price (by linarith only [hs,abs_nonneg (k:ℝ)]))
    hp (gaussianPDFReal_nonneg ..) (by positivity)) ?_
  rw [mul_assoc,mul_assoc,←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (decay_exponent k hs) (by norm_num)

theorem decay_gauge (k : ℤ) (hs : ∀ᵐ v ∂ν, 13.48+|(k:ℝ)|/50 ≤ |x-v|) :
    gauged ν edgePrice x ≤ 43^3*((2.7:ℝ)^90)⁻¹ * decayGrid k := by
  have he : (∫ _ : ℝ, 43^3*((2.7:ℝ)^90)⁻¹ * decayGrid k ∂ν) =
      43^3*((2.7:ℝ)^90)⁻¹ * decayGrid k := by simp
  refine le_trans ?_ he.le
  apply integral_mono_of_nonneg (.of_forall fun v =>
    mul_nonneg (edge_nonneg _) (gaussianPDFReal_nonneg ..)) (integrable_const _)
  filter_upwards [hs] with v hv using decay_density k hv
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentBand.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open TableBound Local.Low V13.Discrete
open Complex (I)

def edgeCoeff := 4*exp 0.02/0.08
def bandCoeff (m : ℝ) := edgeCoeff*(18^3*73*exp ((|m|+13.1/2)^2))

theorem edge_normal (h : enclosed μ m) (k : enclosed ν m)
    (hb : 0 < b) (hj : 0 < j) (hj' : j ≤ 1) (ht : |t| ≤ 1/5) (x : ℝ) :
    ‖complexForce μ ν b j (x+t*I)‖ ≤ edgeCoeff*gauged ν edgePrice x := by
  have hp : |t| ≤ 0.2 := by linarith
  have hh := edge_force h k hb hj (z:=x+t*I) (by simpa using hp)
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,
    add_zero,zero_add,zero_mul] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun v =>
    mul_nonneg (edge_nonneg _) (gaussianPDFReal_nonneg ..)))
  apply le_trans (mul_le_of_le_one_right (by positivity) hj')
  have he := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs] at he
  unfold edgeCoeff
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [he])) (by norm_num)) (by norm_num)

theorem edge_reduced (s : ℝ) : edgePrice s ≤ 18^3*73*exp (s^2/6) := by
  have he := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ s^2/6) 2
  norm_num at he
  have hh : 1+s^4 ≤ 73*exp (s^2/6) := by
    linarith only [he,Real.one_le_exp (by positivity : 0 ≤ s^2/6)]
  rw [mul_assoc]
  exact (edge_upper s).trans (mul_le_mul_of_nonneg_left hh (by norm_num))

theorem edge_density (hv : |v-m| ≤ 13.1/2) (x : ℝ) :
    edgePrice (x-v)*gaussianPDFReal v 1 x ≤
      18^3*73*exp ((|m|+13.1/2)^2) * exp (-(x^2/4)) := by
  have ht : |v| ≤ |m|+13.1/2 := by
    have he := abs_add_le (v-m) m
    rw [sub_add_cancel] at he
    linarith only [he,hv]
  have hs := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hs
  have he : gaussianPDFReal v 1 x ≤ exp (-((x-v)^2)/2) := by
    rw [normalize,Wits.Gaussian.W,sub_sq_comm]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (by linarith only [GridBound.unit_upper])
  refine le_trans (mul_le_mul (edge_reduced _) he (gaussianPDFReal_nonneg ..) (by positivity)) ?_
  rw [mul_assoc (18^3*73:ℝ),mul_assoc (18^3*73:ℝ),←Real.exp_add,←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [hs,sq_nonneg (x-4*v)])) (by norm_num)

theorem edge_shrink (k : enclosed ν m) (x : ℝ) :
    gauged ν edgePrice x ≤ 18^3*73*exp ((|m|+13.1/2)^2) * exp (-(x^2/4)) := by
  have he : (∫ _ : ℝ, 18^3*73*exp ((|m|+13.1/2)^2) * exp (-(x^2/4)) ∂ν) =
      18^3*73*exp ((|m|+13.1/2)^2) * exp (-(x^2/4)) := by simp
  refine le_trans ?_ he.le
  apply integral_mono_of_nonneg (.of_forall fun v =>
    mul_nonneg (edge_nonneg _) (gaussianPDFReal_nonneg ..)) (integrable_const _)
  filter_upwards [k] with v hv using edge_density hv x

theorem force_band (h : enclosed μ m) (k : enclosed ν m)
    (hb : 0 < b) (hj : 0 < j) (hj' : j ≤ 1) :
    Band (complexForce μ ν b j) 5 (10^13) (bandCoeff m) := by
  have hc : 0 < edgeCoeff := by unfold edgeCoeff; positivity
  have ha (x t : ℝ) (ht : |t| ≤ 1/5) : AnalyticAt ℂ (complexForce μ ν b j) (x+t*I) :=
    force_analytic h k hb hj (by simpa using (show |t| ≤ 0.2 by linarith))
  refine ⟨by norm_num,by norm_num,by unfold bandCoeff; positivity,ha,?_,?_⟩
  · intro x t ht
    rw [bandCoeff,mul_assoc]
    exact (edge_normal h k hb hj hj' ht x).trans (mul_le_mul_of_nonneg_left (edge_shrink k x) hc.le)
  intro t ht
  have hm : Continuous (fun x : ℝ => complexForce μ ν b j (x+t*I)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (ha x t ht).continuousAt.tendsto.comp (by fun_prop : ContinuousAt (fun x : ℝ => (x:ℂ)+t*I) x).tendsto
  obtain ⟨_,hi,he⟩ := gauge ν (by unfold edgePrice; fun_prop) edge_int
  have hu := (hi.const_mul edgeCoeff).mono' hm.aestronglyMeasurable
    (.of_forall (edge_normal h k hb hj hj' ht))
  refine ⟨hu,le_trans (integral_mono hu.norm (hi.const_mul edgeCoeff)
    (edge_normal h k hb hj hj' ht)) ?_⟩
  rw [integral_const_mul,he,probReal_univ,one_mul]
  exact edge_magnitude.le
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentRealForce.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open V13.Discrete

def numerator (μ ν : Measure ℝ) (y : ℝ) :=
  ∫ v, ∫ u, Wits.Gaussian.W y u*Wits.Gaussian.W y v*poly (y-u) (v-y) ∂μ ∂ν
def realForce (μ ν : Measure ℝ) (b j y : ℝ) :=
  unitFactor*b*j/0.08 * numerator μ ν y / (b*Z μ y+j*Z ν y)

theorem real_num (h : enclosed μ m) (k : enclosed ν m) (y : ℝ) :
    complexNum μ ν y = (numerator μ ν y : ℂ) := by
  unfold complexNum numerator
  rw [integral_prod_symm _ (pair_int h k _),← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with v
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with u
  simp [pairKernel,complexW,complexH,Wits.Gaussian.W,poly]

theorem force_real (h : enclosed μ m) (k : enclosed ν m) (b j y : ℝ) :
    complexForce μ ν b j y = (realForce μ ν b j y:ℂ) := by
  rw [complexForce,complexDen,complexZ_real,complexZ_real,real_num h k]
  simp only [realForce,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_add]

def rescaled (μ : Measure ℝ) (b q : ℝ) := ENNReal.ofReal (b*q) • μ

theorem rescaled_Z (h : enclosed μ m) (k : enclosed ν m)
    (hb : 0 < b) (hj : 0 < j) (hq : 0 < q) (y : ℝ) :
    density (rescaled μ b q + rescaled ν j q) y = unitFactor*q*(b*Z μ y+j*Z ν y) := by
  have hr := h.int_real (f:=Wits.Gaussian.W y) (by unfold Wits.Gaussian.W;fun_prop)
  have hs := k.int_real (f:=Wits.Gaussian.W y) (by unfold Wits.Gaussian.W;fun_prop)
  rw [density_eq]
  unfold Z rescaled
  rw [integral_add_measure (hr.smul_measure ENNReal.ofReal_ne_top)
    (hs.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal (mul_pos hb hq).le,ENNReal.toReal_ofReal (mul_pos hj hq).le,
    smul_eq_mul,smul_eq_mul]
  ring

theorem normalized_pair (h : enclosed μ m) (k : enclosed ν m)
    (hb : 0 < b) (hj : 0 < j) (hq : 0 < q) (y : ℝ) :
    pairSum (rescaled μ b q+rescaled ν j q) (rescaled μ b q) (rescaled ν j q) y/(0.08*q)
      = realForce μ ν b j y := by
  have hh (u v : ℝ) :
      interaction (rescaled μ b q+rescaled ν j q) u v y =
      unitFactor/(q*(b*Z μ y+j*Z ν y))*(Wits.Gaussian.W y u*Wits.Gaussian.W y v*poly (y-u) (v-y)) := by
    have ha := norm_pos
    have hd := add_pos (mul_pos hb (Zpos μ y)) (mul_pos hj (Zpos ν y))
    rw [interaction,overlap,rescaled_Z h k hb hj hq,normalize,normalize]
    field_simp
    skip
  unfold pairSum activity
  simp_rw [hh]
  unfold rescaled realForce numerator
  simp_rw [integral_smul_measure,ENNReal.toReal_ofReal (mul_pos hb hq).le,
    ENNReal.toReal_ofReal (mul_pos hj hq).le,smul_eq_mul,integral_const_mul]
  have hd := add_pos (mul_pos hb (Zpos μ y)) (mul_pos hj (Zpos ν y))
  field_simp

theorem force_summable (h : enclosed μ m) (k : enclosed ν m)
    (hb : 0 < b) (hj : 0 < j) (hj' : j ≤ 1) :
    Summable (fun n : ℤ => realForce μ ν b j (n/50)) := by
  have hh := (translate_grid (force_band h k hb hj hj') (force_real h k b j) (by norm_num)).1
  rw [show (10:ℝ)*5=50 by norm_num] at hh
  exact hh

theorem force_trapezoid (h : enclosed μ m) (k : enclosed ν m)
    (hb : 0 < b) (hj : 0 < j) (hj' : j ≤ 1) :
    |mesh 50 (realForce μ ν b j) - ∫ x, realForce μ ν b j x| < 10^(-12:ℤ) :=
  infinite_trapezoid (force_band h k hb hj hj') (force_real h k b j)
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentOmitted.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open V13.Discrete
theorem num_flip (h : enclosed μ m) (k : enclosed ν m) (z : ℂ) :
    complexNum ν μ z = -complexNum μ ν z := by
  unfold complexNum
  rw [integral_prod _ (pair_int k h _),integral_prod_symm _ (pair_int h k _),←integral_neg]
  apply integral_congr_ae
  filter_upwards with v
  rw [←integral_neg]
  apply integral_congr_ae
  filter_upwards with u
  unfold pairKernel complexH
  ring

theorem force_flip (h : enclosed μ m) (k : enclosed ν m) (b j x : ℝ) :
    realForce ν μ j b x = -realForce μ ν b j x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg,←force_real k h,←force_real h k,complexForce,complexForce,num_flip h k,
    complexDen,complexDen,add_comm,show unitFactor*j*b=unitFactor*b*j by ring]
  ring

theorem decay_force (h : enclosed μ m) (k : enclosed ν m)
    (hb : 0 < b) (hj : 0 < j) (hj' : j ≤ 7*10^6) (l : ℤ)
    (hs : ∀ᵐ v ∂ν, 13.48+|(l:ℝ)|/50 ≤ |x-v|) :
    |realForce μ ν b j x| ≤ 10^(-22:ℤ)*decayGrid l := by
  have ht := edge_force h k hb hj (z:=(x:ℂ)) (by norm_num)
  rw [force_real h k,Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_im,
    Complex.ofReal_re,zero_pow (by decide : 2≠0),zero_div,Real.exp_zero,mul_one] at ht
  have ha : 0 ≤ decayGrid l := by unfold decayGrid; positivity
  refine ht.trans (le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hj' (by norm_num : (0:ℝ) ≤ 4/0.08))
    (decay_gauge l hs) (integral_nonneg fun _ =>
      mul_nonneg (edge_nonneg _) (gaussianPDFReal_nonneg ..)) (by norm_num)) ?_)
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) ha

def cutIndex (d : ℝ) := ⌊50*(d-14)⌋
def indexList (d : ℝ) :=
  (Finset.Icc (-700:ℤ) 700).filter (fun n : ℤ => |d-(n:ℝ)/50| ≤ 14)
def finiteMesh (d : ℝ) (f : ℝ → ℝ) := (50:ℝ)⁻¹*∑ n ∈ indexList d, f (n/50)

theorem omission (hd : 0 ≤ d) {n : ℤ} (hn : n ∉ indexList d) :
    (14 ≤ (n:ℝ)/50) ∨ ((n:ℝ)/50 ≤ d-14) := by
  by_contra! hh
  apply hn
  rw [indexList,Finset.mem_filter,Finset.mem_Icc]
  refine ⟨⟨?_,?_⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  · exact_mod_cast (show (-700:ℝ) ≤ n by linarith)
  · exact_mod_cast (show (n:ℝ) ≤ 700 by linarith)

theorem omit_right {n : ℤ} (hn : (n:ℝ)/50 ≤ d-14) (hv : |v-d| ≤ 0.5) :
    13.48+|((n-cutIndex d:ℤ):ℝ)|/50 ≤ |(n:ℝ)/50-v| := by
  have hh : n ≤ cutIndex d := Int.le_floor.mpr (by linarith)
  have he : (cutIndex d:ℝ) ≤ 50*(d-14) := Int.floor_le _
  rw [Int.cast_sub,abs_of_nonpos (sub_nonpos.mpr (Int.cast_le.mpr hh))]
  linarith only [he,(abs_le.mp hv).1,neg_le_abs ((n:ℝ)/50-v)]

theorem omit_left {n : ℤ} (hn : 14 ≤ (n:ℝ)/50) (hu : |u| ≤ 0.5) :
    13.48+|((n-700:ℤ):ℝ)|/50 ≤ |(n:ℝ)/50-u| := by
  rw [Int.cast_sub,Int.cast_ofNat,abs_of_nonneg (by linarith : 0 ≤ (n:ℝ)-700)]
  linarith only [(abs_le.mp hu).2,le_abs_self ((n:ℝ)/50-u)]

def lostFee (d : ℝ) (n : ℤ) :=
  10^(-22:ℤ)*(decayGrid (n-700)+decayGrid (n-cutIndex d))

theorem lost_fee (d : ℝ) : HasSum (lostFee d) (10^(-22:ℤ)*(19+19)) :=
  ((decay_translate 700).add (decay_translate (cutIndex d))).mul_left _

theorem fee_point (h : enclosed μ m) (k : enclosed ν m)
    (hb : 0 < b) (hj : 0 < j) (hb' : b ≤ 7*10^6) (hj' : j ≤ 7*10^6) (hd : 0 ≤ d)
    (hl : ∀ᵐ u ∂μ, |u| ≤ 0.5) (hr : ∀ᵐ v ∂ν, |v-d| ≤ 0.5)
    {n : ℤ} (hn : n ∉ indexList d) :
    |realForce μ ν b j (n/50)| ≤ lostFee d n := by
  rcases omission hd hn with hh|hh
  · rw [←abs_neg,←force_flip h k]
    refine le_trans (decay_force k h hj hb hb' (n-700) (hl.mono fun u hu => omit_left hh hu)) ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (by unfold decayGrid;positivity)) (by positivity)
  refine le_trans (decay_force h k hb hj hj' (n-cutIndex d) (hr.mono fun v hv =>
    omit_right hh hv)) ?_
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (by unfold decayGrid;positivity)) (by positivity)
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentTruncated.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open V13.Discrete

theorem lost_sum (d : ℝ) (f : ℝ → ℝ) (hs : Summable (fun n : ℤ => f (n/50)))
    (hb : ∀ n : ℤ, n ∉ indexList d → |f (n/50)| ≤ lostFee d n) :
    |mesh 50 f - finiteMesh d f| < 10^(-21:ℤ) := by
  let F (n : ℤ) := if n ∈ indexList d then f (n/50) else 0
  have hf (n) (hn : n ∉ indexList d) : F n = 0 := if_neg hn
  have he (n : ℤ) : ‖f (n/50)-F n‖ ≤ lostFee d n := by
    rw [Real.norm_eq_abs]
    by_cases hn : n ∈ indexList d
    · rw [show F n=f (n/50) from if_pos hn,sub_self,abs_zero]
      unfold lostFee decayGrid
      positivity
    rw [hf n hn,sub_zero]
    exact hb n hn
  have hh : ∑ n ∈ indexList d, f (n/50) = ∑' n, F n := by
    rw [tsum_eq_sum hf]
    exact Finset.sum_congr rfl fun n hn => (if_pos hn).symm
  have hi := summable_of_ne_finset_zero (L := .unconditional _) hf
  have hu := hs.sub hi
  have hv := (norm_tsum_le_tsum_norm hu.norm).trans
    ((hu.norm.tsum_le_tsum he (lost_fee d).summable).trans_eq (lost_fee d).tsum_eq)
  rw [Real.norm_eq_abs] at hv
  rw [mesh,finiteMesh,hh,←mul_sub,←hs.tsum_sub hi,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<50⁻¹)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hv (by norm_num)) (by norm_num)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem signals_span (hd : d ∈ Icc 0 12.1)
    (hl : ∀ᵐ u ∂μ, |u| ≤ 0.5) (hr : ∀ᵐ v ∂ν, |v-d| ≤ 0.5) :
    enclosed μ (d/2) ∧ enclosed ν (d/2) := by
  constructor
  · filter_upwards [hl] with u hu
    obtain ⟨ha,hb⟩ := abs_le.mp hu
    exact abs_le.mpr ⟨by linarith [hd.2],by linarith [hd.1]⟩
  filter_upwards [hr] with v hv
  obtain ⟨ha,hb⟩ := abs_le.mp hv
  exact abs_le.mpr ⟨by linarith [hd.1],by linarith [hd.2]⟩

theorem finite_trapezoid
    (hb : 0 < b) (hj : 0 < j) (hb' : b ≤ 7*10^6) (hj' : j ≤ 1) (hd : d ∈ Icc 0 12.1)
    (hl : ∀ᵐ u ∂μ, |u| ≤ 0.5) (hr : ∀ᵐ v ∂ν, |v-d| ≤ 0.5) :
    |finiteMesh d (realForce μ ν b j) - ∫ x, realForce μ ν b j x| < 10^(-11:ℤ) := by
  obtain ⟨h,k⟩ := signals_span hd hl hr
  have ha := lost_sum d (realForce μ ν b j) (force_summable h k hb hj hj')
    (fun _ hn => fee_point h k hb hj hb' (by linarith) hd.1 hl hr hn)
  rw [abs_sub_comm] at ha
  exact lt_of_le_of_lt (abs_sub_le _ (mesh 50 (realForce μ ν b j)) _)
    ((add_lt_add ha (force_trapezoid h k hb hj hj')).trans (by norm_num))
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentOuterCost.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open TableBound
theorem Narrow.outer_upper (h : Narrow ν 0.011) (x : ℝ) : ratioF ν x ≤ 1+0.044*(exp (|x|/2)-1-|x|/2) := by
  let c := (exp (0.5*|x|)-1-0.5*|x|)/0.5^2
  have hc : 0 ≤ c := div_nonneg (by linarith only [Real.add_one_le_exp (0.5*|x|)]) (sq_nonneg _)
  have hv : Integrable (fun v : ℝ => v) ν := h.strip.int continuous_id'
  have hs : Integrable (fun v : ℝ => v^2) ν := h.strip.int (by fun_prop)
  have hm : Integrable (fun v : ℝ => 1+v*x) ν := h.strip.int (by fun_prop)
  refine le_trans (b:=∫ v, 1+v*x+c*v^2 ∂ν) ?_ ?_
  · refine integral_mono_ae (h.strip.int (by fun_prop)) (hm.add (hs.const_mul _)) ?_
    filter_upwards [h.limit] with v hv' using half_exp hv' x
  rw [integral_add hm (hs.const_mul _),integral_add (integrable_const _) (hv.mul_const _),
    integral_mul_const,integral_const_mul,h.zero,integral_const,probReal_univ,one_smul]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h.variance hc)).trans_eq ?_
  unfold c
  rw [show |x|/2=0.5*|x| by ring]
  ring


theorem Narrow.outer_cost (h : Narrow ν 0.011) (hx : 0 ≤ x) :
    (∫ v, bell (x-v) ∂ν) ≤ bell x*(1+0.0441*exp (x/2)) := by
  have he (v : ℝ) : bell (x-v)=bell x*exp (v*x-v^2/2) := by
    rw [bell_eq,bell_eq,Quad.shape,Quad.shape,mul_assoc,←Real.exp_add];congr 2;ring
  simp_rw [he]
  rw [integral_const_mul]
  have hh := h.outer_upper x
  rw [abs_of_nonneg hx] at hh
  exact mul_le_mul_of_nonneg_left (hh.trans (by linarith only [hx,Real.exp_pos (x/2)]))
    (gaussianPDFReal_nonneg ..)
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentReverse.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open TableBound
def turn (μ : Measure ℝ) (G : ℝ) := μ.map (fun u => G-u)

instance turn_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] (G : ℝ) : IsProbabilityMeasure (turn μ G) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

omit [IsProbabilityMeasure μ] in
theorem turn_turn (μ : Measure ℝ) (G : ℝ) : turn (turn μ G) G = μ := by
  unfold turn
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def]

omit [IsProbabilityMeasure μ] in
theorem turn_limit (h : Narrow μ V) (G : ℝ) :
    ∀ᵐ u ∂turn μ G, |u-G| ≤ 0.5 := by
  unfold turn
  rw [ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)]
  filter_upwards [h.limit] with v hv
  simpa only [sub_right_comm,sub_self,zero_sub,abs_neg] using hv

theorem turn_cost (h : Narrow μ 0.011) (hg : 4.2 ≤ G) :
    density (turn μ G) (margin G) ≤ bell (G-margin G)*(1+0.0441*exp ((G-margin G)/2)) := by
  have hp : 0 ≤ G-margin G := by linarith only [hg,(margin_size hg).2.1]
  refine le_trans (le_of_eq ?_) (h.outer_cost hp)
  rw [density,turn,integral_map (by fun_prop) (section_int _ _).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with v
  rw [translated_bell,←bell_neg (G-margin G-v),show margin G-(G-v)= -(G-margin G-v) by ring]

theorem turn_W (y u G : ℝ) : Wits.Gaussian.W (G-y) (G-u)=Wits.Gaussian.W y u := by
  unfold Wits.Gaussian.W
  rw [show G-u-(G-y)=y-u by ring,sub_sq_comm]

theorem turn_Z (μ : Measure ℝ) (y G : ℝ) :
    Z (turn μ G) (G-y) = Z μ y := by
  rw [turn,Z,Z,integral_map (by fun_prop) (Wcont _).aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun u => turn_W y u G)

theorem turn_num (μ ν : Measure ℝ) [IsProbabilityMeasure μ] (y G : ℝ) :
    numerator (turn μ G) (turn ν G) (G-y) = -numerator μ ν y := by
  let F := fun w : ℝ × ℝ =>
    Wits.Gaussian.W (G-y) w.2*Wits.Gaussian.W (G-y) w.1*poly (G-y-w.2) (w.1-(G-y))
  have hf : Continuous F := by unfold F Wits.Gaussian.W poly;fun_prop
  have hi : StronglyMeasurable (fun v => ∫ u, F (v,u) ∂turn μ G) :=
    hf.stronglyMeasurable.integral_prod_right'
  unfold numerator
  dsimp only [F] at hi
  rw [show turn ν G=ν.map (fun v => G-v) from rfl,integral_map (by fun_prop) hi.aestronglyMeasurable,←integral_neg]
  apply integral_congr_ae
  filter_upwards with v
  rw [show turn μ G=μ.map (fun u => G-u) from rfl,integral_map (by fun_prop)
    (show Continuous (fun u => Wits.Gaussian.W (G-y) u*Wits.Gaussian.W (G-y) (G-v)*
      poly (G-y-u) (G-v-(G-y))) by unfold Wits.Gaussian.W poly;fun_prop).aestronglyMeasurable,
    ←integral_neg]
  apply integral_congr_ae
  filter_upwards with u
  rw [turn_W,turn_W]
  unfold poly
  ring

theorem turn_force (h : enclosed μ m) (k : enclosed (turn ν G) m) (b j y : ℝ) :
    realForce μ (turn ν G) b j (G-y) = realForce ν (turn μ G) j b y := by
  have ha : realForce (turn ν G) (turn (turn μ G) G) j b (G-y) = -realForce ν (turn μ G) j b y := by
    rw [realForce,realForce,turn_num,turn_Z,turn_Z]
    ring
  rw [turn_turn,force_flip h k] at ha
  exact neg_injective ha
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentExteriorPoint.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open TableBound

theorem kernel_vanish (u : ℝ) :
    Tendsto (fun y : ℝ => gaussianPDFReal u 1 y) atBot (𝓝 0) := by
  have hh : Tendsto (fun x : ℝ => x^2/2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by norm_num)
  have he : Tendsto (fun y : ℝ => u-y) atBot atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [eventually_le_atBot (u-a)] with y hy
    linarith
  have ht := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hh).comp he).const_mul unitFactor
  rw [mul_zero] at ht
  refine ht.congr fun y => ?_
  simp only [Function.comp_apply,normalize,Wits.Gaussian.W,neg_div]

theorem density_vanish (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Tendsto (density ν) atBot (𝓝 0) := by
  have hh : (∫ _ : ℝ, (0:ℝ) ∂ν) = 0 := by simp
  rw [←hh]
  unfold density
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => unitFactor)
    (.of_forall fun y => (section_int ν y).aestronglyMeasurable) ?_ (integrable_const _)
    (.of_forall kernel_vanish)
  refine .of_forall fun y => .of_forall fun v => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (gaussianPDFReal_nonneg ..),normalize]
  exact mul_le_of_le_one_right norm_pos.le (Wle _ _)

theorem derivative_int (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Integrable (deriv (density ν)) := by
  have hh := (gauge ν measurable_id (by simpa using! noise_int 1)).2.1
  refine hh.neg.congr (.of_forall fun y => ?_)
  change -gauged ν id y = _
  rw [gauged,←integral_neg,(first_deriv ν y).deriv]
  apply integral_congr_ae
  filter_upwards with v
  unfold firstKernel
  simp only [id,←neg_mul,neg_sub]

theorem derivative_mass (ν : Measure ℝ) [IsProbabilityMeasure ν] (w : ℝ) :
    (∫ y in Iio w, deriv (density ν) y) = density ν w := by
  rw [←integral_Iic_eq_integral_Iio]
  simpa only [sub_zero] using integral_Iic_of_hasDerivAt_of_tendsto' (a:=w)
    (fun y _ => (first_deriv ν y).differentiableAt.hasDerivAt)
    (derivative_int ν).integrableOn (density_vanish ν)

theorem width_left (hg : 4.2 ≤ G) (hy : y < margin G)
    (hu : |u| ≤ 0.5) (hv : |v-G| ≤ 0.5) :
    poly (y-u) (v-y) ≤ (G+1)*1.451*(v-y) := by
  obtain ⟨h1,h2⟩ := abs_le.mp hu
  obtain ⟨h3,h4⟩ := abs_le.mp hv
  rcases le_total 1 ((y-u)*(v-y)) with h|h
  · exact outer_positive hg hy (by linarith) (by linarith) (by linarith) h
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ y-u+(v-y)) (sub_nonpos.mpr h))
    (mul_nonneg (by linarith) (by linarith [(margin_size hg).2.1]))

theorem outer_num (h : enclosed μ m) (k : enclosed ν m) (hg : 4.2 ≤ G)
    (hl : ∀ᵐ u ∂μ, |u| ≤ 0.5) (hr : ∀ᵐ v ∂ν, |v-G| ≤ 0.5)
    (hy : y < margin G) :
    unitFactor*numerator μ ν y ≤ Z μ y*((G+1)*1.451*deriv (density ν) y) := by
  let F (w : ℝ × ℝ) := Wits.Gaussian.W y w.1*Wits.Gaussian.W y w.2*poly (y-w.1) (w.2-y)
  have hi : Integrable F (μ.prod ν) := compact_int (isCompact_Icc.prod isCompact_Icc)
    (h.prod k) (by unfold F Wits.Gaussian.W poly;fun_prop)
  have hx := h.int_real (f:=Wits.Gaussian.W y) (by unfold Wits.Gaussian.W;fun_prop)
  have hj := hx.mul_prod ((first_int ν y).const_mul ((G+1)*1.451))
  have he : numerator μ ν y = ∫ w, F w ∂μ.prod ν := (integral_prod_symm _ hi).symm
  rw [he,← integral_const_mul,(first_deriv ν y).deriv,← integral_const_mul]
  unfold Z
  rw [← integral_prod_mul]
  apply integral_mono_ae (hi.const_mul _) hj
  have hm : ∀ᵐ w ∂μ.prod ν, |w.1| ≤ 0.5 ∧ |w.2-G| ≤ 0.5 := by
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_le measurable_fst.abs measurable_const).inter
      (measurableSet_le (measurable_snd.sub measurable_const).abs measurable_const))).mpr
    filter_upwards [hl] with u hu
    filter_upwards [hr] with v hv using ⟨hu,hv⟩
  filter_upwards [hm] with w hw
  change unitFactor*F w ≤ Wits.Gaussian.W y w.1*((G+1)*1.451*firstKernel y w.2)
  unfold F
  rw [firstKernel,normalize]
  have ha := mul_le_mul_of_nonneg_left (width_left hg hy hw.1 hw.2)
    (mul_nonneg norm_pos.le (mul_nonneg (Wpos y w.1).le (Wpos y w.2).le))
  linarith only [ha]
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentOuterIntegral.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open TableBound
def outsidePrice (j G : ℝ) :=
  j*(G+1)*1.451/0.08 * bell (G-margin G)*(1+0.0441*exp ((G-margin G)/2))

theorem outside_positive (hg : 4.2 ≤ G) (hy : y < margin G)
    (hr : ∀ᵐ v ∂ν, |v-G| ≤ 0.5) :
    0 ≤ deriv (density ν) y := by
  rw [(first_deriv ν y).deriv]
  apply integral_nonneg_of_ae
  filter_upwards [hr] with v hv
  exact mul_nonneg (by linarith only [hg,hy,(abs_le.mp hv).1,(margin_size hg).2.1])
    (gaussianPDFReal_nonneg ..)

theorem outside_point (h : enclosed μ m) (k : enclosed ν m)
    (hb : 0 < b) (hj : 0 < j) (hg : 4.2 ≤ G)
    (hl : ∀ᵐ u ∂μ, |u| ≤ 0.5) (hr : ∀ᵐ v ∂ν, |v-G| ≤ 0.5)
    (hy : y < margin G) :
    max (realForce μ ν b j y) 0 ≤ j*(G+1)*1.451/0.08 * deriv (density ν) y := by
  have hc : 0 < G := by linarith
  have hd := outside_positive hg hy hr
  have ha := outer_num h k hg hl hr hy
  have hu := Zpos μ y
  have hv := Zpos ν y
  refine max_le ?_ (by positivity)
  rw [realForce,div_le_iff₀ (by positivity)]
  rw [show unitFactor*b*j/0.08 * numerator μ ν y =
    b*j/0.08 * (unitFactor*numerator μ ν y) by ring]
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ b*j/0.08)).trans ?_
  rw [mul_add]
  exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)

theorem positive_left (hl : Narrow μ 0.011) (hr : Narrow ν 0.011)
    (hb : 0 < b) (hj : 0 < j) (hg : 4.2 ≤ G) (hh : G ≤ 12.1) :
    (∫ y in Iio (margin G), max (realForce μ (turn ν G) b j y) 0) ≤ outsidePrice j G := by
  have hh' : G ∈ Icc 0 12.1 := ⟨by linarith,hh⟩
  obtain ⟨h,k⟩ := signals_span hh' hl.limit (turn_limit hr G)
  have hi := ((derivative_int (turn ν G)).const_mul (j*(G+1)*1.451/0.08)).integrableOn
    (s:=Iio (margin G))
  refine le_trans (integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _) hi ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy using
      outside_point h k hb hj hg hl.limit (turn_limit hr G) hy
  rw [integral_const_mul,derivative_mass,outsidePrice,mul_assoc _ (bell _)]
  have hp : 0 < G := by linarith
  exact mul_le_mul_of_nonneg_left (turn_cost hr hg) (by positivity)

theorem positive_right (hl : Narrow μ 0.011) (hr : Narrow ν 0.011)
    (hb : 0 < b) (hj : 0 < j) (hg : 4.2 ≤ G) (hh : G ≤ 12.1) :
    (∫ y in Ioi (G-margin G), max (realForce μ (turn ν G) b j y) 0) ≤ outsidePrice b G := by
  have hh' : G ∈ Icc 0 12.1 := ⟨by linarith,hh⟩
  obtain ⟨h,k⟩ := signals_span hh' hl.limit (turn_limit hr G)
  refine le_trans (le_of_eq ?_) (positive_left hr hl hj hb hg hh)
  rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Iio,
    ←integral_sub_left_eq_self _ volume G]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y < margin G
  · rw [indicator_of_mem (show G-y ∈ Ioi (G-margin G) from by rw [mem_Ioi];linarith),
      indicator_of_mem (mem_Iio.mpr hy),turn_force h k]
  rw [indicator_of_notMem (show G-y ∉ Ioi (G-margin G) from by rw [mem_Ioi];linarith),
    indicator_of_notMem (show y ∉ Iio (margin G) from hy)]
end Wits.Gaussian.V14.Adjacent

end
end

