/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeTailAllocation

@[expose] public section

/- Combining the two groups on each of the two sides.
   The full receiver never occurs in a group's input inequalities.
   This includes the empty-group case without division by its mass. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Allocation
variable {p H h T : ℝ → ℝ} {K α b : ℝ} {O D A B : Set ℝ}
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

structure Group (μ : Measure ℝ) (K : ℝ) (T p H : ℝ → ℝ) (O : Set ℝ) (α : ℝ) where
  A : Set ℝ
  L : ℝ
  f : ℝ → ℝ
  meas : MeasurableSet A
  pos : 0 < L
  mass : μ.real A ≤ α*L
  int : IntegrableOn f A μ
  rows : ∀ᵐ x ∂μ.restrict A, f x ≤ price O p H L K x (T x)

def Group.sum (g : Group μ K T p H O α) := ∫ x in g.A, g.f x ∂μ

structure Ray (μ : Measure ℝ) (K : ℝ) (T p H : ℝ → ℝ) (O : Set ℝ) where
  low : Group μ K T p H O 0.0004
  high : Group μ K T p H O 0.9996
  split : Disjoint low.A high.A

def Ray.states (r : Ray μ K T p H O) := r.low.A ∪ r.high.A
def Ray.sum (r : Ray μ K T p H O) := r.low.sum+r.high.sum

omit [IsProbabilityMeasure μ] in
theorem side_union (ha : Admissible μ T h) (hm : MeasurableSet B) (hs : Disjoint A B) :
    sideCost μ K T h A + sideCost μ K T h B = sideCost μ K T h (A ∪ B) :=
  (setIntegral_union hs hm (row_int ha K).integrableOn (row_int ha K).integrableOn).symm

theorem Ray.bound (r : Ray μ K T p H O) (m : Model p H h) (ha : Admissible μ T h) :
    r.sum ≤ sideCost μ K T h r.states + debit p H h O := by
  have hb (α : ℝ) (g : Group μ K T p H O α) :
      g.sum ≤ sideCost μ K T h g.A + α*debit p H h O :=
    group m ha g.pos g.mass g.int g.rows
  unfold Ray.sum Ray.states
  rw [← side_union ha r.high.meas r.split]
  linarith only [hb _ r.low,hb _ r.high]

theorem both (r : Ray μ K T p H O) (s : Ray μ K T p H Oᶜ)
    (ho : MeasurableSet O) (hd : Disjoint r.states s.states)
    (hs : r.states ∪ s.states ⊆ Dᶜ)
    (hk : 0 ≤ K) (m : Model p H h) (ha : Admissible μ T h) :
    r.sum+s.sum ≤ (∫ y, lost p H h y) + sideCost μ K T h Dᶜ := by
  have h₁ := r.bound m ha
  have h₂ := s.bound m ha
  have h₃ : debit p H h O + debit p H h Oᶜ = ∫ y, lost p H h y :=
    integral_add_compl ho m.integrable
  have h₄ : sideCost μ K T h r.states + sideCost μ K T h s.states ≤
      sideCost μ K T h Dᶜ := by
    rw [side_union ha (show MeasurableSet s.states from s.low.meas.union s.high.meas) hd]
    apply setIntegral_mono_set (row_int ha K).integrableOn _ (.of_forall fun _ hx => hs hx)
    filter_upwards with x
    exact add_nonneg (mul_nonneg hk (sq_nonneg _)) (R_nn _ _)
  linarith only [h₁,h₂,h₃,h₄]

end Wits.Gaussian.V14.Allocation
