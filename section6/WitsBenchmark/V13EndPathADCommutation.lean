/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem obs_rate_truncation (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (q : Bool) (i : Fin 13) :
    |obsRate false q θ i x - obsRate true q θ i x| ≤ 1/10^39 := by
  have h : Integrable (activeDot q θ i x) := (obs_integrability ht hx false q i).2
  simp only [obsRate,obsMu,if_true,Bool.false_eq_true,if_false,
    ←intervalIntegral.integral_of_le (by norm_num : (-60:ℝ) ≤ 60)]
  rw [←Real.norm_eq_abs]
  refine (truncation (A:=1/10^39) (by norm_num) h ?_).trans (by norm_num)
  exact fun y hy => (Real.norm_eq_abs _).le.trans ((active_caps ht hx q i y).2.trans
    (broad_far hy (phase_sizes ht hx i).2.2.2.1))

theorem obs_truncation (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (q : Bool) (i : Fin 13) :
    |obsInt false q θ i x - obsInt true q θ i x| ≤ 1/10^42 := by
  have he (d : Bool) : obsInt d q θ i x =
      ∫ y, rowPart q (fitted0 θ) (cellSeries θ i x) y ∂obsMu d := by
    simp only [obsInt,active_is_row]
  have hr := (real_trunc (measurable_fit θ) (wide_fit ht) (phase_sizes ht hx i).2.2.2.1 q 0).le
  rw [real_row,shortRow,add_sub_add_left_eq_sub,
      intervalIntegral.integral_of_le (by norm_num : (-60:ℝ) ≤ 60)] at hr
  rw [he,he]
  exact hr

theorem obs_continuousOn (ht : |θ-pinned| ≤ 0.004) (d q : Bool) (i : Fin 13) :
    ContinuousOn (obsInt d q θ i) (Icc (-1:ℝ) 1) ∧
    ContinuousOn (obsRate d q θ i) (Icc (-1:ℝ) 1) := by
  have ⟨ho,hd⟩ := phase_rows_cont ht q i
  constructor
  · exact continuousOn_of_dominated
      (fun x hx => (obs_integrability ht (abs_le.mpr hx) d q i).1.aestronglyMeasurable)
      (fun x hx => .of_forall fun y => (Real.norm_eq_abs _).le.trans
        (active_common ht (abs_le.mpr hx) q i y).1) (cap_mu d) (.of_forall fun y =>
          (ho.comp (continuous_id.prodMk (continuous_const (y:=y)))).continuousOn)
  exact continuousOn_of_dominated
    (fun x hx => (obs_integrability ht (abs_le.mpr hx) d q i).2.aestronglyMeasurable)
    (fun x hx => .of_forall fun y => (Real.norm_eq_abs _).le.trans
      (active_common ht (abs_le.mpr hx) q i y).2) (cap_mu d) (.of_forall fun y =>
        (hd.comp (continuous_id.prodMk (continuous_const (y:=y)))).continuousOn)

end Wits.Gaussian.V13.FixedPath
