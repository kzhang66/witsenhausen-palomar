/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterWindows
public import WitsBenchmark.V14OuterFold

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

open V13.FixedPath
variable {ι : Type} [Fintype ι] {μ : Measure ℝ} {ν : ι → Measure ℝ}
    [∀ i, IsFiniteMeasure (ν i)] {U T : ℝ → ℝ} {D : ι → ι → ℝ} {W : ι → ℝ}
    {B : ι → Window} {t : ℝ}

theorem Partition.bands (h : Partition μ ν U T B D W) (ht : t ∈ Icc (0:ℝ) 1) :
    Bands μ ν U (T-U) (1+∑ j, (B j).size) t (fun i => (B i).range t) D W := by
  refine ⟨h.split,?_,?_,fun i => Window.radius (h.narrow i) ht,?_,?_,h.widths⟩
  · intro i
    exact ⟨h.positive i,le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => Window.size_nonneg _),h.initial,h.finalSignal.sub h.initial,h.cap i⟩
  · exact fun i => (h.fits i).mono fun _ hx => Window.between hx ht
  · intro i u hu v hv
    unfold Window.range at hu hv ⊢
    constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]
  · intro i j hji u hu v hv
    exact ⟨(h.distant i j hji).1,Window.separated (h.distant i j hji).2 ht hu hv⟩

variable [Nonempty ι] [DecidableEq ι] [IsFiniteMeasure μ]

theorem fold_along {L : ℝ} (hl : L ≤ 50)
    (h : Partition (μ.restrict (Icc (-L) L)) ν U T B D W)
    (he : ∀ i, Table (weights ν) D W i) (ht : t ∈ Icc (0:ℝ) 1) :
    let φ := fun a => fittedJ (μ.restrict (Icc (-L) L)) 0.04 (along U T a)
    DifferentiableAt ℝ φ t ∧ DifferentiableAt ℝ (deriv φ) t ∧
      (1/2)*deriv (deriv φ) t ≥ 0.04*(∫ x in Icc (-L) L, (T x-U x)^2 ∂μ) := by
  intro φ
  have hb := h.bands ht
  have hx : ∀ᵐ x ∂μ.restrict (Icc (-L) L), |x| ≤ 50 :=
    (ae_restrict_mem measurableSet_Icc).mono fun x hy => (abs_le.mpr hy).trans hl
  have hd := differentiated hb.global_data (by norm_num) hx 0.04 t
  exact ⟨hd.1.differentiableAt,hd.2.differentiableAt,fold_restricted hl hb he⟩

end Wits.Gaussian.V14.Outer
