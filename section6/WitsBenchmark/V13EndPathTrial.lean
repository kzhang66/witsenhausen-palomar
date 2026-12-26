/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathCorridor

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

variable {ν : Fin 13 → Measure Ω} [∀ i, IsFiniteMeasure (ν i)]
  {A E L : Fin 13 → ℝ}

def rangeAt (A L : Fin 13 → ℝ) (a : ℝ) (i : Fin 13) :=
  {s | |s-blend a (A i) (L i)| ≤ 0.33 ∧ allowed A i s}

theorem range_mid (A L : Fin 13 → ℝ) (a : ℝ) (i : Fin 13)
    (u : ℝ) (hu : u ∈ rangeAt A L a i) (v : ℝ) (hv : v ∈ rangeAt A L a i) :
    (u+v)/2 ∈ rangeAt A L a i := by
  refine ⟨(band_diameter hu.1 hv.1).2,fun hi => ?_,fun hi => ?_⟩
  · linarith [hu.2.1 hi,hv.2.1 hi]
  · linarith [hu.2.2 hi,hv.2.2 hi]

structure Trial (μ : Measure Ω) (ν : Fin 13 → Measure Ω) [∀ i, IsFiniteMeasure (ν i)]
    (U V : Ω → ℝ) (M : ℝ) (A E L : Fin 13 → ℝ) : Prop where
  split : μ = ∑ i, ν i
  data : ∀ i, Data (ν i) U V M
  central : ∀ i, |A i-E i| ≤ 0.0000005
  ordered : StrictMono E
  gaps : ∀ i j, j ≠ i → 5.5 ≤ separation E i j
  endpoints : ∀ i, ∀ᵐ x ∂ν i, |U x-A i| ≤ 0.20 ∧
    |U x+V x-L i| ≤ 0.33 ∧ allowed A i (U x+V x)

omit [IsFiniteMeasure μ] in
theorem trial_bands (h : Trial μ ν U V M A E L) (ha : a ∈ Icc (0:ℝ) 1) :
    Bands μ ν U V M a (rangeAt A L a) (separation E) := by
  refine ⟨h.split,h.data,?_,fun i => ⟨blend a (A i) (L i),fun _ hs => hs.1⟩,
    range_mid A L a,fun i j hj _ hu _ hv =>
      ⟨h.gaps i j hj,band_gap h.central h.ordered hj hu.2 hv.2⟩⟩
  intro i
  filter_upwards [h.endpoints i] with x hx
  obtain ⟨hu,ht,hb⟩ := hx
  have hh : allowed A i (U x) := by
    rw [abs_le] at hu
    exact ⟨fun _ => by linarith,fun _ => by linarith⟩
  rw [show current U V a x = blend a (U x) (U x+V x) by
    simp only [current,position,atTime,blend];ring]
  exact ⟨blend_abs ha hu ht,blend_allowed ha hh hb⟩

theorem segment_lower {X : Ω → ℝ} {N W : ℝ} (hμ : Data μ U V M)
    (h' : Data μ (fun x => U x-X x) V N) (hw : W^2 = ∫ x, V x^2 ∂μ)
    (h : Trial μ ν U V M A E L) (ht : ∀ i, SixBounds (weights ν) (separation E) i) :
    ∀ t ∈ Icc (0:ℝ) 1, 0.08*W^2 ≤ deriv (deriv (paymentCost μ X U V 0.04)) t :=
  fun _ ha => fixed_convexity hμ h' hw (trial_bands h ha) ht

end Wits.Gaussian.V13.FixedPath
