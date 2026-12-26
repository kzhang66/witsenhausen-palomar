/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKDirection

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {K t W M N : ℝ}
  {μ : Measure (Fin (n+1) × ℝ)} [IsFiniteMeasure μ] {V : Fin (n+1) × ℝ → ℝ}

def labelled (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (t : ℝ)
    (i : Fin (n+1)) : Measure (Fin (n+1) × ℝ) :=
  ((volume.restrict (Ioc (left (C i) t) (right (C i) t))).withDensity
    (fun x => ENNReal.ofReal (f x))).map (fun x => (i,x))

def joinedMeasure (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (t : ℝ) :=
  ∑ i, labelled C f t i

def signalAt (C : Fin (n+1) → Cell) (t : ℝ) (p : Fin (n+1) × ℝ) :=
  val (C p.1) t p.2

omit [IsFiniteMeasure μ] in
theorem grid_integral (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (hsplit : μ = joinedMeasure C f t)
    {g : Fin (n+1) × ℝ → ℝ} (hg : Integrable g μ) :
    (∫ p, g p ∂μ) = ∑ i, ∫ x in left (C i) t..right (C i) t, g (i,x)*f x := by
  rw [hsplit,joinedMeasure] at hg ⊢
  have hi := integrable_finsetSum_measure.mp hg
  rw [integral_finsetSum_measure hi]
  refine Finset.sum_congr rfl fun i hi' => ?_
  have h := hi i hi'
  unfold labelled at h ⊢
  rw [integral_map (show Measurable (fun x : ℝ => (i,x)) by fun_prop).aemeasurable
    h.aestronglyMeasurable,integral_withDensity_eq_integral_toReal_smul hf.measurable.ennreal_ofReal
    (.of_forall fun x => ENNReal.ofReal_lt_top),intervalIntegral.integral_of_le (hs i).le]
  exact integral_congr_ae (.of_forall fun x => by
    simp only [ENNReal.toReal_ofReal (hp x).le,smul_eq_mul,mul_comm])

theorem observed_grid (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (hsplit : μ = joinedMeasure C f t)
    (h : Data μ (signalAt C t) V M) (y : ℝ) :
    mass μ (signalAt C t) V 0 y = total C f y 0 t ∧
    avg μ (signalAt C t) V (factor y 0 0) = linear C f y 0 0 t := by
  have hi := average_integrable h (F:=bell y 0) (by unfold bell gauss atTime;fun_prop)
  have hj := average_integrable h (F:=factor y 0 0) (by unfold factor bell gauss atTime;fun_prop)
  unfold mass avg total linear
  rw [grid_integral hf hp hs hsplit hi,grid_integral hf hp hs hsplit hj]
  constructor <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
    unfold slab <;> apply intervalIntegral.integral_congr <;> intro x _ <;>
    simp only [bell,atTime,position,signalAt,factor,inside,Flow.density,zed,
      zero_mul,mul_zero,add_zero,sub_zero,mul_assoc]

end Wits.Gaussian.V13.FixedPath
