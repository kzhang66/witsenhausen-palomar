/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterSources

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13 V13.Flow
open V13.FixedPath
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → ℝ} {a y M : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ι → Measure Ω}
  [∀ i, IsFiniteMeasure (ν i)] {D₀ : ι → ι → ℝ} {J : ι → Set ℝ} {i : ι} {c z B : ℝ}
structure Bands (μ : Measure Ω) (ν : ι → Measure Ω) [∀ i, IsFiniteMeasure (ν i)]
    (U V : Ω → ℝ) (M a : ℝ) (J : ι → Set ℝ) (D₀ : ι → ι → ℝ) (W : ι → ℝ) : Prop where
  split : μ = ∑ i, ν i
  data : ∀ i, Data (ν i) U V M
  support : ∀ i, ∀ᵐ x ∂ν i, current U V a x ∈ J i
  radius : ∀ i, ∃ m, ∀ u ∈ J i, |u-m| ≤ W i / 2
  mid : ∀ i, ∀ u ∈ J i, ∀ v ∈ J i, (u+v)/2 ∈ J i
  distant : ∀ i j, j ≠ i → ∀ u ∈ J i, ∀ v ∈ J j, 5.39 ≤ D₀ i j ∧ D₀ i j ≤ |v-u|

  widths : ∀ i, W i = 0.42 ∨ W i = 0.52

variable {W : ι → ℝ}

theorem band_diameter {u v m W : ℝ} (hu : |u-m| ≤ W/2) (hv : |v-m| ≤ W/2) :
    |v-u| ≤ W := by
  rw [abs_le] at hu hv ⊢
  constructor <;> linarith

omit [DecidableEq ι] in
theorem sum_avg (hs : μ = ∑ i, ν i) (h : ∀ i, Data (ν i) U V M)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    avg μ U V f = ∑ i, avg (ν i) U V f := by
  unfold avg
  rw [hs]
  exact integral_finsetSum_measure (fun i _ => average_integrable (h i) hf)

omit [DecidableEq ι] in
theorem cover (h : Bands μ ν U V M a J D₀ W) :
    ∀ᵐ x ∂μ, ∃ i, current U V a x ∈ J i := by
  rw [h.split,←Measure.sum_fintype,Measure.ae_sum_iff]
  exact fun i => (h.support i).mono (fun _ hx => ⟨i,hx⟩)

theorem cell_sums (h : Bands μ ν U V M a J D₀ W) (i : ι) (y c : ℝ) :
    mass μ U V a y = mass (ν i) U V a y +
      ∑ j ∈ Finset.univ.erase i, mass (ν j) U V a y ∧
    offsetMoment μ U V a y c = offsetMoment (ν i) U V a y c +
      ∑ j ∈ Finset.univ.erase i, offsetMoment (ν j) U V a y c := by
  unfold mass offsetMoment
  constructor
  · rw [sum_avg h.split h.data (by unfold bell gauss atTime;fun_prop)]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  · rw [sum_avg h.split h.data (by unfold factor bell gauss atTime;fun_prop)]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm


end Wits.Gaussian.V14.Outer
