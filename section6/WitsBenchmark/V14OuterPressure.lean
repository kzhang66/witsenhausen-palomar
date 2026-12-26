/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterIncident

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

variable {u r v x y a b : ℝ} {p : Parameters} {f g : ℝ → ℝ}

structure Branch (f : ℝ → ℝ) (u v : ℝ) : Prop where
  continuous : ContinuousOn f (Icc u v)
  derivs : ∀ x ∈ Ioo u v, DifferentiableAt ℝ f x ∧ deriv f x ∈ Icc (0:ℝ) 0.042

theorem Branch.difference (h : Branch f u v) (hx : u ≤ x) (hy : y ≤ v) (hxy : x ≤ y) :
    0 ≤ f y-f x ∧ f y-f x ≤ 0.042*(y-x) := by
  rcases hxy.eq_or_lt with rfl|hxy
  · simp
  have hi := Ioo_subset_Ioo hx hy
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) hxy
    (h.continuous.mono (Icc_subset_Icc hx hy)) (fun t ht => (h.derivs t (hi ht)).1.hasDerivAt)
  have hh := (h.derivs z (hi hz)).2
  rw [←(eq_div_iff (sub_pos.mpr hxy).ne').mp he]
  exact ⟨mul_nonneg hh.1 (sub_nonneg.mpr hxy.le),
    mul_le_mul_of_nonneg_right hh.2 (sub_nonneg.mpr hxy.le)⟩

theorem Branch.integrable (h : Branch f u v) (p : Parameters) :
    IntegrableOn f (Ioc u v) p.source :=
  (h.continuous.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

theorem branch_incident (hu : u < r) (hv : r < v) (hm : r-u ≤ 8.35)
    (hf : Branch f u r) (hg : Branch g r v)
    (hd : a ≤ intervalMean p g r v - intervalMean p f u r)
    (he : intervalMean p g r v-r ≤ 4.15) : Incident p r (f r) (g r) a := by
  let t := fun x => if x ≤ r then f x else g x
  have hl : f =ᵐ[p.source.restrict (Ioc u r)] t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using (if_pos hx.2).symm
  have hr : g =ᵐ[p.source.restrict (Ioc r v)] t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using (if_neg (not_le.mpr hx.1)).symm
  have hl' : intervalMean p f u r = intervalMean p t u r := by
    unfold intervalMean;rw [integral_congr_ae hl]
  have hr' : intervalMean p g r v = intervalMean p t r v := by
    unfold intervalMean;rw [integral_congr_ae hr]
  rw [hl',hr'] at hd
  rw [hr'] at he
  refine ⟨t,u,v,hu,hv,hm,(hf.integrable p).congr hl,(hg.integrable p).congr hr,?_,?_,hd,he⟩
  · filter_upwards [hl,ae_restrict_mem measurableSet_Ioc] with x hx hh
    rw [←hx]
    linarith only [(hf.difference hh.1.le le_rfl hh.2).2]
  · filter_upwards [hr,ae_restrict_mem measurableSet_Ioc] with x hx hh
    rw [←hx]
    have h := hg.difference le_rfl hh.2 hh.1.le
    constructor <;> linarith

def retainedLower (r : ℝ) := if r < 25 then (7.19:ℝ) else if r < 30 then 7.50 else 7.85

theorem retained12 (h : retainedLower r ≤ a) : 7.18 ≤ a := by
  unfold retainedLower at h
  split_ifs at h <;> linarith

theorem retained13 (hr : r ∈ Icc (31.47:ℝ) 32.47) (h : retainedLower r ≤ a) : 7.84 ≤ a := by
  rw [retainedLower,if_neg (by linarith only [hr.1]),if_neg (by linarith only [hr.1])] at h
  linarith

end Wits.Gaussian.V14.Outer
