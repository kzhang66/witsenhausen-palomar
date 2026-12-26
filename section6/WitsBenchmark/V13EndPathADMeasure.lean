/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADEnclose
public import WitsBenchmark.V13EndPathADActiveContinuity_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

def obsMu (cutoff : Bool) : Measure ℝ :=
  if cutoff then volume.restrict (Ioc (-60:ℝ) 60) else volume

def obsInt (d q : Bool) (t : ℝ) (i : Fin 13) (x : ℝ) :=
  ∫ y, activeObs q t i x y ∂obsMu d
def obsRate (d q : Bool) (t : ℝ) (i : Fin 13) (x : ℝ) :=
  ∫ y, activeDot q t i x y ∂obsMu d

theorem cap_mu (d : Bool) : Integrable commonCap (obsMu d) := by
  cases d
  · exact commonCap_int
  exact commonCap_int.integrableOn

theorem wide_nearby (ht : |θ-pinned| < 0.004) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Metric.ball θ r, |t-pinned| ≤ 0.004 := by
  refine ⟨0.004-|θ-pinned|,sub_pos.mpr ht,fun t h => ?_⟩
  rw [Metric.mem_ball,Real.dist_eq] at h
  linarith only [h,abs_sub_le t θ pinned]

theorem obs_integrability (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (d q : Bool) (i : Fin 13) :
    Integrable (activeObs q θ i x) (obsMu d) ∧ Integrable (activeDot q θ i x) (obsMu d) := by
  obtain ⟨ho,hd⟩ := phase_rows_cont ht q i
  exact ⟨(cap_mu d).mono' (continuous_slice ho x).aestronglyMeasurable
    (.of_forall fun y => (Real.norm_eq_abs _).le.trans (active_common ht hx q i y).1),
    (cap_mu d).mono' (continuous_slice hd x).aestronglyMeasurable
    (.of_forall fun y => (Real.norm_eq_abs _).le.trans (active_common ht hx q i y).2)⟩

theorem obs_integral_diff (ht : |θ-pinned| < 0.004) (hx : |x| ≤ 1) (d q : Bool) (i : Fin 13) :
    HasDerivAt (fun t => obsInt d q t i x) (obsRate d q θ i x) θ := by
  obtain ⟨r,hr,hh⟩ := wide_nearby ht
  obtain ⟨ho,hd⟩ := obs_integrability ht.le hx d q i
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=obsMu d)
    (F:=fun t => activeObs q t i x) (F':=fun t => activeDot q t i x) (Metric.ball_mem_nhds _ hr) ?_ ho
    hd.aestronglyMeasurable ?_ (cap_mu d) ?_).2
  · filter_upwards [Metric.ball_mem_nhds θ hr] with t ht'
    exact (obs_integrability (hh t ht') hx d q i).1.aestronglyMeasurable
  · exact .of_forall fun y t ht' => (Real.norm_eq_abs _).le.trans
      (active_common (hh t ht') hx q i y).2
  exact .of_forall fun y t ht' => active_diff (hh t ht') q i x y

end Wits.Gaussian.V13.FixedPath
