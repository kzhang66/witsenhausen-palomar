/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathBands

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → ℝ} {a y M : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ι → Measure Ω}
  [∀ i, IsFiniteMeasure (ν i)] {D₀ : ι → ι → ℝ} {J : ι → Set ℝ} {i : ι} {c z B : ℝ}

theorem sum_remote (h : Bands μ ν U V M a J D₀) (hc : c ∈ J i)
    (hy : |y-c| ≤ z) (hz : z ≤ 2.15) (hB : 0 ≤ B) (ht : tableRow (weights ν) D₀ z i ≤ B) :
    0 ≤ mass μ U V a y-mass (ν i) U V a y ∧
    6.16*(mass μ U V a y-mass (ν i) U V a y) ≤ B*mass (ν i) U V a y ∧
    |offsetMoment μ U V a y c| ≤ (0.66+B)*mass (ν i) U V a y := by
  let S := Finset.univ.erase i
  obtain ⟨m,hm'⟩ := h.radius i
  have hi := bound_inside (h.data i) hy ((h.support i).mono fun _ hx =>
    (band_diameter (hm' _ hc) (hm' _ hx)).1)
  have hj (j : ι) (hmem : j ∈ S) :
      6.16 * mass (ν j) U V a y ≤ remoteCap (ν j) z (D₀ i j) ∧
      |offsetMoment (ν j) U V a y c| ≤ remoteCap (ν j) z (D₀ i j) := by
    have hh := h.distant i j (Finset.mem_erase.mp hmem).1 c hc
    haveI : NeZero (ν j) := ⟨(h.data j).nonzero⟩
    obtain ⟨x,hx⟩ := (h.support j).exists
    exact bound_outside (h.data j) hy hz (hh _ hx).1
      ((h.support j).mono fun _ hu => (hh _ hu).2)
  have hs := (weighted_remote (h.data i) D₀ ht).trans (mul_le_mul_of_nonneg_left hi.1 hB)
  obtain ⟨hm,hn⟩ := cell_sums h i y c
  rw [hm,add_sub_cancel_left,hn]
  refine ⟨Finset.sum_nonneg (fun j _ => (mass_pos (h.data j) _ _).le),?_,?_⟩
  · rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun j hj' => (hj j hj').1).trans hs
  · rw [add_mul]
    apply (abs_add_le _ _).trans
    refine add_le_add hi.2 (le_trans ?_ hs)
    have hn' : |∑ j ∈ S, offsetMoment (ν j) U V a y c| ≤
        ∑ j ∈ S, |offsetMoment (ν j) U V a y c| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le S (fun j => offsetMoment (ν j) U V a y c)
    exact hn'.trans (Finset.sum_le_sum fun j hj' => (hj j hj').2)

variable [IsFiniteMeasure μ]

theorem control_density (hμ : Data μ U V M) (h : Bands μ ν U V M a J D₀) (hc : c ∈ J i)
    (hy : |y-c| ≤ z) (hz : z ≤ 2.15) (hB : 0 ≤ B) (ht : tableRow (weights ν) D₀ z i ≤ B) :
    |post μ U V a y-c| ≤ 0.66+B ∧
      0 ≤ (mass μ U V a y-mass (ν i) U V a y)/mass (ν i) U V a y ∧
      (mass μ U V a y-mass (ν i) U V a y)/mass (ν i) U V a y ≤ B/6.16 := by
  obtain ⟨hp,hq,hr⟩ := sum_remote h hc hy hz hB ht
  have hm := mass_pos (h.data i) a y
  have hn := lt_of_lt_of_le hm (sub_nonneg.mp hp)
  refine ⟨?_,div_nonneg hp hm.le, (div_le_div_iff₀ hm (by norm_num : (0:ℝ)<6.16)).mpr (by linarith only [hq])⟩
  have hu : post μ U V a y-c = offsetMoment μ U V a y c/mass μ U V a y := by
    unfold post offsetMoment
    rw [shift_first hμ y a c,sub_div,mul_div_cancel_right₀ _ hn.ne']
  rw [hu,abs_div,abs_of_pos hn]
  exact (div_le_iff₀ hn).mpr (hr.trans (mul_le_mul_of_nonneg_left
    (sub_nonneg.mp hp) (by linarith)))

end Wits.Gaussian.V13.FixedPath
