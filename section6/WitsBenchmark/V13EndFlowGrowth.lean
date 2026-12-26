/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowLikelihood

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem local_lipschitz {u : ℝ → ℝ} {l r : ℝ} (hu : ContDiff ℝ 1 u) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Icc l r, ∀ s ∈ Icc l r, |u x-u s| ≤ L*|x-s| := by
  have hh : Continuous (deriv u) := hu.continuous_deriv le_rfl
  obtain ⟨L,hL⟩ := (isCompact_Icc (a:=l) (b:=r)).exists_bound_of_continuousOn hh.continuousOn
  refine ⟨|L|,abs_nonneg _,?_⟩
  intro x hx s hs
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (fun a _ => hu.differentiable (by simpa using le_rfl) a)
      (fun a ha => (hL a ha).trans (le_abs_self _)) (convex_Icc l r) hs hx

theorem linear_growth (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ j, left (C j) t < right (C j) t)
    (i : ι) (hc : ContDiff ℝ 1 (C i).u) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, (x = left (C i) t ∨ x = right (C i) t) →
      ∀ y : ℝ, gauss (y-val (C i) t x)/total C f y 0 t ≤ B * (1+|y|) := by
  obtain ⟨K,_,hd,hh⟩ := nearby C hf hs
  have hw := hh t (Metric.mem_ball_self hd)
  let l := left (C i) t
  let r := right (C i) t
  have hl : l < r := hs i
  have hj : 0 < min (r-l) 1 := lt_min (sub_pos.mpr hl) zero_lt_one
  obtain ⟨a,_,ha⟩ := (isCompact_Icc (a:=l) (b:=r)).exists_isMinOn
    (nonempty_Icc.mpr hl.le) hf.continuousOn
  obtain ⟨L,hL,hu⟩ := local_lipschitz (l:=l) (r:=r) hc
  refine ⟨rateLimit K L (min (r-l) 1) (f a),?_,?_⟩
  · have := hp a
    unfold rateLimit
    positivity
  · intro x hx y
    have hm : x ∈ Icc l r := by
      rcases hx with hx|hx <;> rw [hx]
      · exact left_mem_Icc.mpr hl.le
      · exact right_mem_Icc.mpr hl.le
    exact boundary_likelihood hf hp hw (hp a) hj (min_le_right _ _) hL i
      (min_le_left _ _) (fun _ hs' => ha hs') hx (hu x hm) y

end Wits.Gaussian.V13.Flow
