/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracEdgeCase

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

def clipped (r s : ℝ) := min (profileD r s) 0.35

def dd (r v a z x : ℝ) := min (clipped r (x-a)) (clipped v (z-x))

theorem clipped_up (hr : r ≤ 0.35) (hx : 0 ≤ x) (hxy : x ≤ y) :
    clipped r x ≤ clipped r y := min_le_min_right _ (d_up hr hx hxy)

theorem clipped_ends (hr : 0.16 ≤ r) (hs : 3.16 ≤ s) :
    clipped r s = 0.35 := min_eq_right (d_far hr (by linarith : 2.4 ≤ s)).le

theorem dd_ordered (hr : r ≤ 0.35) (hv : v ≤ 0.35)
    (ha : a ≤ x) (hy : x ≤ y) (hz : y ≤ z)
    (hh : clipped r (y-a) ≤ clipped v (z-y)) :
    clipped r (x-a) ≤ clipped v (z-x) :=
  (clipped_up hr (sub_nonneg.mpr ha) (sub_le_sub_right hy a)).trans
    (hh.trans (clipped_up hv (sub_nonneg.mpr hz) (sub_le_sub_left hy z)))

theorem dd_split (hr : r ≤ 0.35) (hv : v ≤ 0.35)
    {i j : ℤ} (hij : i ≤ j) :
    ∃ k ∈ Finset.Icc i j, ∀ d ∈ Finset.Ioo i j,
      dd r v (site i) (site j) (site d) = if d ≤ k then clipped r (site d-site i)
        else clipped v (site j-site d) := by
  classical
  let H (d : ℤ) := clipped r (site d-site i) ≤ clipped v (site j-site d)
  let S := (Finset.Icc i j).filter (fun d => d=i ∨ H d)
  have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hij⟩,Or.inl rfl⟩
  have hd : S.Nonempty := ⟨i,hi⟩
  let k := S.max' hd
  obtain ⟨hk,hh⟩ := Finset.mem_filter.mp (show k ∈ S from Finset.max'_mem _ _)
  refine ⟨k,hk,?_⟩
  intro d h
  obtain ⟨h1,h2⟩ := Finset.mem_Ioo.mp h
  rw [dd]
  split
  next hx =>
    rcases hh with he|he
    · omega
    exact min_eq_left (dd_ordered hr hv (grid_order.mpr h1.le) (grid_order.mpr hx)
      (grid_order.mpr (Finset.mem_Icc.mp hk).2) he)
  next hx =>
    apply min_eq_right
    apply le_of_not_gt
    intro hh'
    exact hx (Finset.le_max' S d (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨h1.le,h2.le⟩,.inr hh'.le⟩))

theorem dd_price (ha : move a t ≤ x) (hz : x ≤ move z t) (r v : ℝ) :
    dd r v (move a t) (move z t) x ≤ roundedD r a x t ∧
    dd r v (move a t) (move z t) x ≤ roundedD v z x t ∧
    dd r v (move a t) (move z t) x ≤ 0.35 := by
  rw [roundedD,roundedD,abs_of_nonneg (sub_nonneg.mpr ha),abs_sub_comm x (move z t),
    abs_of_nonneg (sub_nonneg.mpr hz)]
  exact ⟨(min_le_left _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_left _ _),(min_le_left _ _).trans (min_le_right _ _)⟩

end Wits.Gaussian.Local.Sites
