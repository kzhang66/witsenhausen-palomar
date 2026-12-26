/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGrid
public import WitsBenchmark.V14OuterPosterior
public import WitsBenchmark.V14OuterNarrowNear
public import WitsBenchmark.V14OuterWideNear
public import WitsBenchmark.V13EndPathEffort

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
variable [IsFiniteMeasure μ] {W : ι → ℝ}

theorem different_sign (h : Data μ U V M) (a u v : ℝ) (hl : 5.39 ≤ |v-u|)
    (hu : endpoint (V13.FixedPath.post μ U V a) u) (hv : endpoint (V13.FixedPath.post μ U V a) v) :
    0 ≤ ∫ y, w μ U V a u v y*Wits.Variation.P (y-u) (y-v) := by
  rcases le_total u v with hf|hf
  · rw [abs_of_nonneg (sub_nonneg.mpr hf)] at hl
    exact far_pair h a u v hl hu hv
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hf)] at hl
    refine le_trans (far_pair h a v u hl hv hu) (le_of_eq ?_)
    exact integral_congr_ae (.of_forall fun y => by unfold w Wits.Variation.P;ring)


theorem endpoints (hμ : Data μ U V M) (h : Bands μ ν U V M a J D₀ W) (hc : c ∈ J i)
    (ht : Table (weights ν) D₀ W i) : endpoint (V13.FixedPath.post μ U V a) c := by
  constructor
  · exact fun _ hy => (control_density hμ h hc hy (by norm_num)).1.trans ht.first
  · exact fun _ hy => (control_density hμ h hc hy (by norm_num)).1.trans ht.second

theorem Narrow.all_columns (hμ : Data μ U V M) (h : Bands μ ν U V M a J D₀ W) (hc : c ∈ J i)
    (ht : Narrow.Columns (weights ν) D₀ W i) : Narrow.DensityBounds μ (ν i) U V a c := by
  intro x hx
  obtain ⟨z,hz,hz',hh⟩ := Narrow.select ht hx
  have he := (control_density hμ h hc (y:=c+x) (by rwa [add_sub_cancel_left]) hz').2
  exact ⟨he.1,he.2.trans hh⟩

theorem Wide.all_columns (hμ : Data μ U V M) (h : Bands μ ν U V M a J D₀ W) (hc : c ∈ J i)
    (ht : Wide.Columns (weights ν) D₀ W i) : Wide.DensityBounds μ (ν i) U V a c := by
  intro x hx
  obtain ⟨z,hz,hz',hh⟩ := Wide.select ht hx
  have he := (control_density hμ h hc (y:=c+x) (by rwa [add_sub_cancel_left]) hz').2
  exact ⟨he.1,he.2.trans hh⟩

theorem pair_from_columns (hμ : Data μ U V M) (h : Bands μ ν U V M a J D₀ W)
    (ht : ∀ i, Table (weights ν) D₀ W i) {u v : ℝ} {j : ι} (hu : u ∈ J i) (hv : v ∈ J j) :
    0 ≤ ∫ y, w μ U V a u v y*Wits.Variation.P (y-u) (y-v) := by
  by_cases hj : j = i
  · subst j
    obtain ⟨m,hm⟩ := h.radius i
    have hd := band_diameter (hm _ hu) (hm _ hv)
    rcases h.widths i with hw|hw
    · have hh : Narrow.smallCell (ν i) U V a := ⟨m,(h.support i).mono fun _ hx =>
        (hm _ hx).trans (by rw [hw];norm_num)⟩
      rw [hw] at hd
      exact (Narrow.same_sign hμ (h.data i) hh u v hd
        (Narrow.all_columns hμ h (h.mid i u hu v hv) ((ht i).narrow hw))).le
    · have hh : Wide.smallCell (ν i) U V a := ⟨m,(h.support i).mono fun _ hx =>
        (hm _ hx).trans (by rw [hw];norm_num)⟩
      rw [hw] at hd
      exact (Wide.same_sign hμ (h.data i) hh u v hd
        (Wide.all_columns hμ h (h.mid i u hu v hv) ((ht i).wide hw))).le
  · obtain ⟨hd,he⟩ := h.distant i j hj u hu v hv
    exact different_sign hμ a u v (hd.trans he) (endpoints hμ h hu (ht i))
      (endpoints hμ h hv (ht j))

theorem fitted_convexity (hμ : Data μ U V M) (h : Bands μ ν U V M a J D₀ W)
    (ht : ∀ i, Table (weights ν) D₀ W i) :
    0 ≤ deriv (deriv (mmse μ U V)) a := by
  apply reduce_pairs hμ a
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (cover h),
    Measure.quasiMeasurePreserving_snd.ae (cover h)] with p hp hq
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hq
  exact pair_from_columns hμ h ht hi hj

theorem fixed_convexity {X : Ω → ℝ} {N : ℝ} (hμ : Data μ U V M)
    (h' : Data μ (fun x => U x-X x) V N) (K : ℝ)
    (h : Bands μ ν U V M a J D₀ W) (ht : ∀ i, Table (weights ν) D₀ W i) :
    2*K*(∫ x, V x^2 ∂μ) ≤ deriv (deriv (paymentCost μ X U V K)) a := by
  rw [(segment_cost hμ h' K a).2.deriv]
  exact le_add_of_nonneg_right (fitted_convexity hμ h ht)

end Wits.Gaussian.V14.Outer
