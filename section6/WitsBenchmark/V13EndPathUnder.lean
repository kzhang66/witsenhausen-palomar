/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathLocal

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

def mmse (μ : Measure Ω) (U V : Ω → ℝ) (t : ℝ) := ∫ y, fit μ U V t y
def mmseD (μ : Measure Ω) (U V : Ω → ℝ) (t : ℝ) := ∫ y, firstVar μ U V t y
def mmseDD (μ : Measure Ω) (U V : Ω → ℝ) (t : ℝ) := ∫ y, secondVar μ U V t y

theorem under_integral (h : Data μ U V M) (a : ℝ) :
    Integrable (fit μ U V a) ∧ Integrable (firstVar μ U V a) ∧
    Integrable (secondVar μ U V a) ∧ HasDerivAt (mmse μ U V) (mmseD μ U V a) a ∧
    HasDerivAt (mmseD μ U V) (mmseDD μ U V a) a := by
  obtain ⟨R,B,_,hb⟩ := local_bound h a
  have he := hb a (Metric.mem_ball_self zero_lt_one)
  have hi := (weighted_int R).const_mul B
  obtain ⟨_,_,_,hf,hg,hk⟩ := observation_cont h a
  have ht := hi.mono' hf.aestronglyMeasurable (.of_forall fun y => by
    rw [Real.norm_eq_abs];exact (he y).1)
  have h₁ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fit μ U V) (F':=firstVar μ U V) (x₀:=a) (Metric.ball_mem_nhds _ zero_lt_one)
    (.of_forall fun t => (observation_cont h t).2.2.2.1.aestronglyMeasurable)
    ht hg.aestronglyMeasurable (.of_forall fun y t ht => by
      rw [Real.norm_eq_abs];exact (hb t ht y).2.1) hi
    (.of_forall fun y t _ => (point_variations h t y).1)
  have h₂ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=firstVar μ U V) (F':=secondVar μ U V) (x₀:=a) (Metric.ball_mem_nhds _ zero_lt_one)
    (.of_forall fun t => (observation_cont h t).2.2.2.2.1.aestronglyMeasurable)
    h₁.1 hk.aestronglyMeasurable (.of_forall fun y t ht => by
      rw [Real.norm_eq_abs];exact (hb t ht y).2.2) hi
    (.of_forall fun y t _ => (point_variations h t y).2)
  exact ⟨ht,h₁.1,h₂.1,h₁.2,h₂.2⟩

theorem fitted_second (h : Data μ U V M) (a : ℝ) :
    deriv (deriv (mmse μ U V)) a = ∫ y,
      (avg μ U V (diag y (post μ U V a y) a) -
        2*(avg μ U V (l1 y (post μ U V a y) a))^2/mass μ U V a y) := by
  have hd : deriv (mmse μ U V) = mmseD μ U V :=
    funext fun t => (under_integral h t).2.2.2.1.deriv
  rw [hd,(under_integral h a).2.2.2.2.deriv,mmseDD]
  refine integral_congr_ae (.of_forall fun y => ?_)
  rw [secondVar,postD]
  simp only [div_eq_mul_inv]
  ring

end Wits.Gaussian.V13.FixedPath
