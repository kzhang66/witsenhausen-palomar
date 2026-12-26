/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GeoArithmetic_M
public import WitsBenchmark.V11InlineNorm
public import WitsBenchmark.V14TabPiCheck
public import WitsBenchmark.V13EndJointSquares_T
public import Mathlib.Lean.Expr.Basic
public import WitsBenchmark.V13EndNodeNormal_T
public import WitsBenchmark.BConv

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

theorem retained_mass (hp : p.σ=5) (hr : 5.5 ≤ r) : 0.8 < p.source.real (Iic r) := by
  have h1 : unitFactor ≤ 0.4 := by
    have hu := TableBound.normal_box.2
    norm_num only [TableBound.prec,TableBound.cHigh] at hu
    linarith
  have h2 : 1.82 ≤ exp (5.5^2/50) := by
    have hh := pow_le_pow_left₀ (by norm_num)
      (Real.add_one_le_exp (5.5^2/50/40)) 40
    rw [← exp_nat_mul,show ((40:ℕ):ℝ)*(5.5^2/50/40)=5.5^2/50 by norm_num] at hh
    exact le_trans (by norm_num) hh
  have h3 := strict_revenue hp 5.5
  have h4 : dens p 5.5 ≤ 0.044 := by
    rw [Numbers.source_density hp,div_le_iff₀ (exp_pos _)]
    linarith only [h1,h2]
  have h5 : tail p r ≤ tail p 5.5 := measureReal_mono (Ioi_subset_Ioi hr)
  rw [← compl_Ioi,measureReal_compl measurableSet_Ioi,probReal_univ]
  change 0.8 < 1-tail p r
  linarith only [h3,h4,h5]

theorem effort_budget (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5) :
    (∫ x, (T x-x)^2 ∂p.source) ≤ 0.167/0.04 := by
  have hb : p.k^2*(∫ x, (T x-x)^2 ∂p.source) ≤ p.optimum :=
    (le_add_of_nonneg_right (integral_nonneg (μ := p.source.prod noise)
      (f := squareErr T (p.fit T)) fun _ => sq_nonneg _)).trans ht.2.1.le
  rw [hk] at hb
  linarith only [hb,Wits.Gaussian.V14.Red.classical_upper hk hp]

theorem conditional_norm (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hr : 5.5 ≤ r) :
    let μ := kept p.source (Iic r) T
    Integrable (fun u => u^2) μ ∧
    Real.sqrt (∫ u, u^2 ∂μ) ≤
      (5+Real.sqrt (0.167/0.04))/Real.sqrt (p.source.real (Iic 5.5)) := by
  have ha := (source_halves p r).1
  have hs := (signal_moment p.source_moment.1 ht.1).1
  have hi : Integrable (fun u => u^2) (kept p.source (Iic r) T) :=
    (integrable_map_measure (by apply Continuous.aestronglyMeasurable;fun_prop) ht.1.sig.aemeasurable).mpr (cond_integrable ha hs)
  refine ⟨hi,?_⟩
  have hh := V11.Inline.effort_minkowski ht.1
  rw [hp,integral_map ht.1.sig.aemeasurable (by apply Continuous.aestronglyMeasurable;fun_prop)] at hh
  have h1 := Real.sqrt_le_sqrt (effort_budget ht hk hp)
  have h2 := setIntegral_le_integral (s:=Iic r) hs (.of_forall fun x => sq_nonneg (T x))
  have h3 : p.source.real (Iic 5.5) ≤ p.source.real (Iic r) :=
    measureReal_mono (Iic_subset_Iic.mpr hr)
  have h4 := retained_mass hp (le_refl (5.5:ℝ))
  rw [kept,integral_map ht.1.sig.aemeasurable (by apply Continuous.aestronglyMeasurable;fun_prop),
    ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    ← div_eq_inv_mul,← Measure.real_def,Real.sqrt_div (integral_nonneg fun _ => sq_nonneg _)]
  apply le_trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _))
  apply le_trans (div_le_div_of_nonneg_right (show Real.sqrt (∫ x, (T x)^2 ∂p.source) ≤
    5+Real.sqrt (0.167/0.04) by linarith only [h1,hh]) (Real.sqrt_nonneg _))
  exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos_of_pos (by linarith))
    (Real.sqrt_le_sqrt h3)

theorem norm_number (hp : p.σ=5) :
    11.4+(5+Real.sqrt (0.167/0.04))/Real.sqrt (p.source.real (Iic 5.5)) < 20 := by
  have h1 : Real.sqrt (0.167/0.04) ≤ 2.1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have h2 : 0.89 < Real.sqrt (p.source.real (Iic 5.5)) :=
    Real.lt_sqrt (by norm_num) |>.mpr (by linarith [retained_mass hp (le_refl (5.5:ℝ))])
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ (by linarith)]
  linarith

end Wits.Gaussian.V14.Geo
