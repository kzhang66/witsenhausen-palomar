/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeBranchLift

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open ClassicalBounds ClassicalBounds.Strips Central Reference
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
variable {θ : ℝ} {v : Fin 14 → ℝ} {T : ℝ → ℝ} {l : ℝ → Fin 13} {x W : ℝ}

theorem raised_cont (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) :
    Continuous (raised θ v i) := by
  unfold raised realSignal cellSeries
  apply Continuous.add _ continuous_const
  refine continuous_finsetSum _ fun j _ => Continuous.mul continuous_const ?_
  apply (cheb_cont _).comp
  unfold localZ
  fun_prop

private theorem square_diff (a b : ℝ) : (a-b)^2 ≤ 2*(a^2+b^2) := by
  linarith only [sq_nonneg (a+b)]

theorem residual_regular (ht : T ∈ classical.canonical) (θ : ℝ) (v : Fin 14 → ℝ)
    (hl : Measurable l) :
    Measurable (residualD T θ v l) ∧
    Integrable (fun x => residualD T θ v l x ^ 2) classical.source := by
  let f := fun i => raised θ v i
  let F := fun x => f (l x) x
  have hf (i) : Continuous (f i) := raised_cont θ v i
  have hm : Measurable F := by
    have he : F = fun x => ∑ i, {z | l z = i}.indicator (f i) x := by
      funext x
      rw [Finset.sum_eq_single_of_mem (l x) (Finset.mem_univ (l x)),
        indicator_of_mem (show x ∈ {z | l z = l x} from rfl)]
      intro i _ h
      exact indicator_of_notMem (show x ∉ {z | l z = i} from Ne.symm h) _
    rw [he]
    exact Finset.measurable_sum _ (fun i _ =>
      (hf i).measurable.indicator (measurableSet_eq_fun hl measurable_const))
  have hr : Measurable (residualD T θ v l) := (ht.1.sig.sub hm).indicator mid_meas
  refine ⟨hr,?_⟩
  have he : mid = Icc (-49.4:ℝ) 49.4 := by
      ext y;change (¬ (49.4:ℝ) < |y|) ↔ _
      rw [not_lt,abs_le,mem_Icc]
  have hF : Integrable (mid.indicator (fun x => ∑ i, f i x ^ 2)) classical.source := by
    rw [integrable_indicator_iff mid_meas,he]
    exact (continuous_finsetSum _ (fun i _ => (hf i).pow 2)).integrableOn_Icc
  have hT := (signal_moment classical.source_moment.1 ht.1).1
  apply ((hT.add hF).const_mul 2).mono' (hr.pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Pi.add_apply,residualD]
  by_cases h : x ∈ mid
  · rw [indicator_of_mem h,indicator_of_mem h]
    have hh := Finset.single_le_sum (f:=fun i => f i x ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ (l x))
    change (T x-f (l x) x)^2 ≤ _
    apply le_trans (b:=2*(T x^2 + (f (l x) x)^2))
    · exact square_diff _ _
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) (by norm_num)
  rw [indicator_of_notMem h,indicator_of_notMem h,zero_pow (by decide : 2 ≠ 0)]
  positivity

end Wits.Gaussian.V14.Inward.Arc
