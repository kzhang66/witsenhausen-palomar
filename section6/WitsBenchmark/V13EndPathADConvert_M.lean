/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathADGapChecked

@[expose] public section

/-! ### V13EndPathADConvert -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem nominal_xy (ht : |θ-pinned| ≤ 0.004) (g : ℝ → ℝ → ℝ) (i : Fin 13) :
    (∫ x in phaseCut θ i.castSucc..phaseCut θ i.succ, sourcePdf x * g x (realSignal θ i x)) =
    referenceW (fun t => argW θ i t*g (argX θ i t) (cellSeries θ i t)) := by
  let a := phaseLength θ i/2
  let b := (phaseCut θ i.succ+phaseCut θ i.castSucc)/2
  let f := fun x => sourcePdf x*g x (realSignal θ i x)
  have hp := wide_len ht i
  have hh : a ≠ 0 := by unfold a;positivity
  have h₁ : a*(-1)+b = phaseCut θ i.castSucc := by unfold a b phaseLength;ring
  have h₂ : a*1+b = phaseCut θ i.succ := by unfold a b phaseLength;ring
  have he : (∫ t in (-1:ℝ)..1, a*f (a*t+b)) =
      ∫ x in phaseCut θ i.castSucc..phaseCut θ i.succ, f x := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_add f hh,
      h₁,h₂,smul_eq_mul,mul_inv_cancel_left₀ hh]
  refine he.symm.trans (intervalIntegral.integral_congr ?_)
  intro t _
  change a*(sourcePdf (argX θ i t)*g (argX θ i t) (realSignal θ i (argX θ i t))) =
    (a*sourcePdf (argX θ i t))*g (argX θ i t) (cellSeries θ i t)
  rw [argX,phase_cell_value ht,mul_assoc]

theorem wide_fit_physical (ht : |θ-pinned| ≤ 0.004) (y : ℝ) :
    nominalReceiver θ y = fitted0 θ y := by
  unfold nominalReceiver fitted0 density0 moment0
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [nominal_xy ht (fun _ u => u*gauss (y-u))]
    refine intervalIntegral.integral_congr ?_
    intro t _
    simp only [rowMass,argW]
    ring
  · exact Finset.sum_congr rfl fun i _ => nominal_xy ht (fun _ u => gauss (y-u)) i

theorem wide_vanish (ht : |θ-pinned| ≤ 0.004) (y : ℝ) :
    ∑ i, referenceW (momentDiff θ y (fitted0 θ y) i) = 0 := by
  have hp := (wide_den ht y).ne'
  have he : moment0 θ y-density0 θ y*fitted0 θ y = 0 := by
    rw [fitted0,mul_div_cancel₀ _ hp,sub_self]
  rw [←he,moment0,density0,Finset.sum_mul,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold referenceW momentDiff
  have hc := mass_cont θ y i
  rw [←intervalIntegral.integral_mul_const,←intervalIntegral.integral_sub
    ((hc.fun_mul (series_cont θ i)).intervalIntegrable _ _)
    ((hc.fun_mul continuous_const).intervalIntegrable _ _)]
  simp only [mul_sub]


end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathADFubini -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem phase_product {G : ℝ → ℝ → ℝ} {B : ℝ → ℝ}
    (hc : Continuous (Function.uncurry G)) (hi : Integrable B)
    (hb : ∀ x, |x| ≤ 1 → ∀ y, |G x y| ≤ B y) :
    Integrable (Function.uncurry G) ((volume.restrict (Ioc (-1:ℝ) 1)).prod volume) := by
  have hh : Integrable (fun _ => (1:ℝ)) (volume.restrict (Ioc (-1:ℝ) 1)) := integrable_const _
  apply (hh.mul_prod hi).mono' hc.aestronglyMeasurable
  have hm : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioc (-1:ℝ) 1)).prod volume,
      p.1 ∈ Ioc (-1:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst (μ:=volume.restrict (Ioc (-1:ℝ) 1))
      (ν:=(volume:Measure ℝ))).ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hm] with p hp
  rw [one_mul,Real.norm_eq_abs]
  exact hb _ (abs_le.mpr ⟨hp.1.le,hp.2⟩) _

theorem phase_exchange {G : Fin 13 → ℝ → ℝ → ℝ} {B : ℝ → ℝ}
    (hc : ∀ i, Continuous (Function.uncurry (G i))) (hi : Integrable B)
    (hb : ∀ i x, |x| ≤ 1 → ∀ y, |G i x y| ≤ B y) :
    (∑ i, referenceW (fun x => ∫ y, G i x y)) = ∫ y, ∑ i, referenceW (fun x => G i x y) := by
  have h (i : Fin 13) := phase_product (hc i) hi (hb i)
  simp only [referenceW,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]
  have hm (i : Fin 13) (_ : i ∈ Finset.univ) :
      Integrable (fun y => ∫ x in Ioc (-1:ℝ) 1, G i x y) := (h i).integral_prod_right
  rw [integral_finsetSum _ hm]
  exact Finset.sum_congr rfl fun i _ => integral_integral_swap (f:=G i) (h i)

end Wits.Gaussian.V13.FixedPath
end
end
