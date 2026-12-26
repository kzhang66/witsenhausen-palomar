/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADGapLimits

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem phase_average_diff {f g : ℝ → ℝ → ℝ} {B : ℝ}
    (ht : |θ-pinned| < 0.004)
    (hc : ∀ t, |t-pinned| < 0.004 → ContinuousOn (f t) (Icc (-1:ℝ) 1) ∧
      ContinuousOn (g t) (Icc (-1:ℝ) 1))
    (hd : ∀ t, |t-pinned| < 0.004 → ∀ x, |x| ≤ 1 → HasDerivAt (fun s => f s x) (g t x) t)
    (hb : ∀ t, |t-pinned| < 0.004 → ∀ x, |x| ≤ 1 → |g t x| ≤ B) :
    HasDerivAt (fun t => referenceW (f t)) (referenceW (g θ)) θ := by
  have hr : 0 < 0.004-|θ-pinned| := sub_pos.mpr ht
  have hh (t : ℝ) (hp : t ∈ Metric.ball θ (0.004-|θ-pinned|)) : |t-pinned| < 0.004 := by
    rw [Metric.mem_ball,Real.dist_eq] at hp
    linarith only [hp,abs_sub_le t θ pinned]
  simp only [referenceW,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict (Ioc (-1:ℝ) 1))
    (F:=f) (F':=g) (bound:=fun _ => B) (Metric.ball_mem_nhds _ hr) ?_
    ((hc θ ht).1.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (((hc θ ht).2.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    ?_ (integrable_const _) ?_).2
  · filter_upwards [Metric.ball_mem_nhds θ hr] with t hp
    exact ((hc t (hh t hp)).1.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx t hp
    exact (Real.norm_eq_abs _).le.trans (hb t (hh t hp) x (abs_le.mpr ⟨hx.1.le,hx.2⟩))
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx t hp
  exact hd t (hh t hp) x (abs_le.mpr ⟨hx.1.le,hx.2⟩)

def tailSum (θ : ℝ) := (∑ i, referenceW (bodyGap θ i)) + ∑ k, seamGap θ k

theorem tailSum_diff (ht : |θ-pinned| < 0.004) : HasDerivAt tailSum (dTail θ) θ :=
  (HasDerivAt.sum (u:=Finset.univ) (A:=fun i t => referenceW (bodyGap t i))
    (fun i _ => phase_average_diff (f:=fun t => bodyGap t i) (g:=fun t => bodyGapRate t i)
      ht (fun _ h => bodyGap_cont h.le i) (fun _ h _ hx => bodyGap_diff h hx i)
        (fun _ h _ hx => bodyGap_limit h.le hx i))).add
    (HasDerivAt.sum (u:=Finset.univ) (A:=fun k t => seamGap t k) fun k _ => seamGap_diff ht k)

end Wits.Gaussian.V13.FixedPath
