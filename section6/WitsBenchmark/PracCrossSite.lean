/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPriceMeeting

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

theorem crossing_point (hu : 0 ≤ u ∧ u ≤ 0.16) (hv : 0 ≤ v ∧ v ≤ 0.16)
    (hx : a ≤ x) (hy : y ≤ z) (hd : 4.6 ≤ z-a) (he : y=x+0.04)
    (h1 : rawG u (x-a) ≤ rawG v (z-x)) (h2 : rawG v (z-y) ≤ rawG u (y-a))
    (h3 : x-a < 3.45) (h4 : z-y < 3.45) :
    ∃ c ∈ Icc x y, poly u (c-a) = poly v (z-c) ∧ |c-(a+z)/2| < 0.471 := by
  have ha : y-a ≤ 3.49 := by linarith only [he,h3]
  have hz : z-x ≤ 3.49 := by linarith only [he,h4]
  rw [rawG,min_eq_left h3.le] at h1
  rw [rawG,min_eq_left h4.le] at h2
  have h5 := h1.trans (poly_extend hv.1 hz)
  have h6 := h2.trans (poly_extend hu.1 ha)
  let f (c : ℝ) := poly u (c-a)-poly v (z-c)
  have hc : Continuous f := by unfold f poly;fun_prop
  have hxy : x ≤ y := by linarith only [he]
  obtain ⟨c,hc',hf⟩ := intermediate_value_Icc hxy hc.continuousOn
    (show (0:ℝ) ∈ Icc (f x) (f y) from ⟨sub_nonpos.mpr h5,sub_nonneg.mpr h6⟩)
  have hr := sub_eq_zero.mp hf
  exact ⟨c,hc',hr,meet_midpoint hu hv (hx.trans hc'.1) (hc'.2.trans hy)
    ((sub_le_sub_right hc'.2 a).trans ha) ((sub_le_sub_left hc'.1 z).trans hz) hd hr⟩

variable {i j l r : ℤ}
theorem GEdge.crossing (e : GEdge h a z i j l r) (hu : l+r = j-i-1) :
    ∃ c ∈ Icc (site (i+l)) (site (j-r)),
      poly (balance h a) (c-a) = poly (balance h z) (z-c) ∧ |c-(a+z)/2| < 0.471 := by
  have h1 := e.first
  have h2 := e.second
  have hx := (e.take1 (i+l) (by omega)).mpr le_rfl
  have hy := (e.take2 (j-r) (by omega)).mpr le_rfl
  have ha : a ≤ site (i+l) := by
    have h3 := abs_lt.mp e.one
    have h4 : (38:ℝ) ≤ l := by exact_mod_cast h1.1
    unfold site at *
    push_cast
    linarith only [h3.1,h4]
  have hz : site (j-r) ≤ z := by
    have h3 := abs_lt.mp e.two
    have h4 : (38:ℝ) ≤ r := by exact_mod_cast h2.1
    unfold site at *
    push_cast
    linarith only [h3.2,h4]
  have hs : site (j-r) = site (i+l)+0.04 := by
    rw [show j-r = i+l+1 by omega,site,site,Int.cast_add,Int.cast_one];ring
  have hp := hx.2.1
  have hq := hy.2.1
  have hd := takes_distance e.left.1 e.lo hx
  have he := takes_distance e.right.1 e.hi hy
  have hxy : site (i+l) ≤ site (j-r) := by linarith only [hs]
  simp only [bid,if_pos e.lo,if_pos e.hi,abs_of_nonneg (sub_nonneg.mpr ha),
    abs_of_nonneg (sub_nonneg.mpr (ha.trans hxy)),abs_sub_comm (site (j-r)) z,
    abs_sub_comm (site (i+l)) z,abs_of_nonneg (sub_nonneg.mpr hz),
    abs_of_nonneg (sub_nonneg.mpr (hxy.trans hz))] at hp hq hd he
  exact crossing_point e.left e.right ha hz e.step.le hs hp hq hd he

end Wits.Gaussian.Local.Sites
