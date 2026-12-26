/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathOtherCells

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ι → Measure Ω}
  [∀ i, IsFiniteMeasure (ν i)] {D₀ : ι → ι → ℝ} {J : ι → Set ℝ} {i : ι} {c z B : ℝ}

theorem endpoints (hμ : Data μ U V M) (h : Bands μ ν U V M a J D₀) (hc : c ∈ J i)
    (ht : SixBounds (weights ν) D₀ i) : endpoint (post μ U V a) c := by
  constructor
  · exact fun _ hy => (control_density hμ h hc hy (by norm_num) (by norm_num) ht.1).1
  · exact fun _ hy => (control_density hμ h hc hy (by norm_num) (by norm_num) ht.2.2.1).1

theorem all_columns (hμ : Data μ U V M) (h : Bands μ ν U V M a J D₀) (hc : c ∈ J i)
    (ht : SixBounds (weights ν) D₀ i) : DensityBounds μ (ν i) U V a c := by
  intro x hx
  have hs {z B : ℝ} (hx : |x| ≤ z) (hz : z ≤ 2.15) (hB : 0 ≤ B)
      (ht : tableRow (weights ν) D₀ z i ≤ B) :
      0 ≤ excess μ (ν i) U V a c x ∧ excess μ (ν i) U V a c x ≤ B/6.16 :=
    (control_density hμ h hc (y:=c+x) (by rwa [add_sub_cancel_left]) hz hB ht).2
  unfold threshold
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ht
  split_ifs with h1 h2 h3 h4 h5
  · exact hs h1 (by norm_num) (by norm_num) h₁
  · exact hs h2 (by norm_num) (by norm_num) h₂
  · exact hs h3 (by norm_num) (by norm_num) h₃
  · exact hs h4 (by norm_num) (by norm_num) h₄
  · exact hs h5 (by norm_num) (by norm_num) h₅
  · exact hs hx (by norm_num) (by norm_num) h₆

theorem pair_from_columns (hμ : Data μ U V M) (h : Bands μ ν U V M a J D₀)
    (ht : ∀ i, SixBounds (weights ν) D₀ i) {u v : ℝ} {j : ι} (hu : u ∈ J i) (hv : v ∈ J j) :
    0 ≤ ∫ y, w μ U V a u v y*Wits.Variation.P (y-u) (y-v) := by
  by_cases hj : j = i
  · subst j
    obtain ⟨m,hm⟩ := h.radius i
    have hh : smallCell (ν i) U V a := ⟨m,(h.support i).mono fun _ hx => hm _ hx⟩
    have hd := (band_diameter (hm _ hu) (hm _ hv)).1
    exact (same_sign hμ (h.data i) hh u v hd
      (all_columns hμ h (h.mid i u hu v hv) (ht i))).le
  · obtain ⟨hd,he⟩ := h.distant i j hj u hu v hv
    exact different_sign hμ a u v (hd.trans he) (endpoints hμ h hu (ht i))
      (endpoints hμ h hv (ht j))

theorem fitted_convexity (hμ : Data μ U V M) (h : Bands μ ν U V M a J D₀)
    (ht : ∀ i, SixBounds (weights ν) D₀ i) :
    0 ≤ deriv (deriv (mmse μ U V)) a := by
  apply reduce_pairs hμ a
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (cover h),
    Measure.quasiMeasurePreserving_snd.ae (cover h)] with p hp hq
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hq
  exact pair_from_columns hμ h ht hi hj

theorem fixed_convexity {X : Ω → ℝ} {N W : ℝ} (hμ : Data μ U V M)
    (h' : Data μ (fun x => U x-X x) V N) (hw : W^2 = ∫ x, V x^2 ∂μ)
    (h : Bands μ ν U V M a J D₀) (ht : ∀ i, SixBounds (weights ν) D₀ i) :
    0.08*W^2 ≤ deriv (deriv (paymentCost μ X U V 0.04)) a := by
  rw [classical_effort hμ h' hw]
  exact le_add_of_nonneg_right (fitted_convexity hμ h ht)

end Wits.Gaussian.V13.FixedPath
