/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterQuantities
public import WitsBenchmark.V14OuterCells

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

open V13.Flow V13.FixedPath
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → ℝ} {a y M : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ι → Measure Ω}
  [∀ i, IsFiniteMeasure (ν i)] {D₀ : ι → ι → ℝ} {J : ι → Set ℝ} {i : ι} {c z B : ℝ}
variable {W : ι → ℝ}

def weights (ν : ι → Measure Ω) (i : ι) := (ν i).real univ

omit [DecidableEq ι] in
theorem Bands.width_pos (h : Bands μ ν U V M a J D₀ W) (i : ι) : 0 ≤ W i := by
  rcases h.widths i with h|h <;> linarith

omit [DecidableEq ι] in
theorem compare_remote (h : Bands μ ν U V M a J D₀ W) (hc : c ∈ J i)
    (hy : |y-c| ≤ z) (hz : z ≤ 2.3) {j : ι} (hj : j ≠ i) :
    mass (ν j) U V a y ≤ likelihood (weights ν) D₀ W z i j * mass (ν i) U V a y ∧
    |offsetMoment (ν j) U V a y c| ≤
      ((D₀ i j+W i)*likelihood (weights ν) D₀ W z i j)*mass (ν i) U V a y := by
  obtain ⟨m,hm⟩ := h.radius i
  have hi := (bound_inside (h.data i) hy ((h.support i).mono fun _ hx =>
    band_diameter (hm _ hc) (hm _ hx))).1
  have hh := h.distant i j hj c hc
  haveI : NeZero (ν j) := ⟨(h.data j).nonzero⟩
  obtain ⟨x,hx⟩ := (h.support j).exists
  have hd := (hh _ hx).1
  have he := bound_outside (h.data j) hy (h.width_pos i) hz hd
    ((h.support j).mono fun _ hu => (hh _ hu).2)
  have hl : 0 ≤ likelihood (weights ν) D₀ W z i j :=
    likelihood_nonneg (positive_mass (h.data i)).le (positive_mass (h.data j)).le
  have hq : (ν j).real univ * gauss (D₀ i j-z) ≤
      likelihood (weights ν) D₀ W z i j * mass (ν i) U V a y :=
    (likelihood_ratio (weights ν) D₀ W z i j (positive_mass (h.data i))).le.trans
      (mul_le_mul_of_nonneg_left hi hl)
  rw [mul_assoc (D₀ i j+W i)]
  exact ⟨he.1.trans hq,he.2.trans (mul_le_mul_of_nonneg_left hq
    (by linarith only [hd,h.width_pos i]))⟩

theorem remote_sums (h : Bands μ ν U V M a J D₀ W) (hc : c ∈ J i)
    (hy : |y-c| ≤ z) (hz : z ≤ 2.3) :
    0 ≤ mass μ U V a y-mass (ν i) U V a y ∧
    mass μ U V a y-mass (ν i) U V a y ≤ odds (weights ν) D₀ W z i*mass (ν i) U V a y ∧
    |offsetMoment μ U V a y c| ≤ height (weights ν) D₀ W z i * mass (ν i) U V a y := by
  let S := Finset.univ.erase i
  obtain ⟨m,hm'⟩ := h.radius i
  have hi := bound_inside (h.data i) hy ((h.support i).mono fun _ hx =>
    band_diameter (hm' _ hc) (hm' _ hx))
  obtain ⟨hm,hn⟩ := cell_sums h i y c
  rw [hm,add_sub_cancel_left,hn]
  refine ⟨Finset.sum_nonneg (fun j _ => (mass_pos (h.data j) _ _).le),?_,?_⟩
  · rw [odds,Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => (compare_remote h hc hy hz (Finset.mem_erase.mp hj).1).1
  · rw [height,add_mul,Finset.sum_mul]
    apply (abs_add_le _ _).trans
    refine add_le_add hi.2 ?_
    have hn' : |∑ j ∈ S, offsetMoment (ν j) U V a y c| ≤
        ∑ j ∈ S, |offsetMoment (ν j) U V a y c| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le S (fun j => offsetMoment (ν j) U V a y c)
    exact hn'.trans (Finset.sum_le_sum fun j hj =>
      (compare_remote h hc hy hz (Finset.mem_erase.mp hj).1).2)

variable [IsFiniteMeasure μ]

theorem control_density (hμ : Data μ U V M) (h : Bands μ ν U V M a J D₀ W) (hc : c ∈ J i)
    (hy : |y-c| ≤ z) (hz : z ≤ 2.3) :
    |V13.FixedPath.post μ U V a y-c| ≤ height (weights ν) D₀ W z i ∧
      0 ≤ (mass μ U V a y-mass (ν i) U V a y)/mass (ν i) U V a y ∧
      (mass μ U V a y-mass (ν i) U V a y)/mass (ν i) U V a y ≤ odds (weights ν) D₀ W z i := by
  obtain ⟨hp,hq,hr⟩ := remote_sums h hc hy hz
  have hm := mass_pos (h.data i) a y
  have hn := lt_of_lt_of_le hm (sub_nonneg.mp hp)
  refine ⟨?_,div_nonneg hp hm.le,(div_le_iff₀ hm).mpr hq⟩
  have hu : V13.FixedPath.post μ U V a y-c = offsetMoment μ U V a y c/mass μ U V a y := by
    unfold V13.FixedPath.post offsetMoment
    rw [shift_first hμ y a c,sub_div,mul_div_cancel_right₀ _ hn.ne']
  rw [hu,abs_div,abs_of_pos hn]
  have hh : 0 ≤ height (weights ν) D₀ W z i :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hr) hm
  exact (div_le_iff₀ hn).mpr (hr.trans (mul_le_mul_of_nonneg_left (sub_nonneg.mp hp) hh))

end Wits.Gaussian.V14.Outer
