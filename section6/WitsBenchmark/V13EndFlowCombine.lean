/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowRebase

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

def rD (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (t : ℝ) (w : Direction n)
    (i : Fin (n+1)) (v z : ℝ) :=
  D (postAt C f t (v+z)) (v+z) v * rel C f t w i (v+z)

def rE (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (t : ℝ) (w : Direction n)
    (i : Fin (n+1)) (v z : ℝ) :=
  E (postAt C f t (v+z)) (v+z) v * rel C f t w i (v+z)

theorem rate_rows (h : Joined C) (f : ℝ → ℝ) (t : ℝ)
    (w : Direction n) (i : Fin (n+1)) (v : ℝ) :
    rD C f t w i v = rowII (rebase C t w) f v (w.1 i) 0 ∧
    rE C f t w i v = valueII (rebase C t w) f v (w.1 i) 0 := by
  constructor <;> funext z <;>
    simp only [rD,rE,rowII,valueII,numerator_eq (linked h t w),pair_gap,rel,
      zero_mul,add_zero,(same_state C f t w _).1,D,E,add_sub_cancel_left]

theorem rate_int (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (hc : ∀ i, ContDiff ℝ 1 (C i).u)
    (w : Direction n) (i : Fin (n+1)) (v : ℝ) :
    Integrable (rD C f t w i v) ∧ Integrable (rE C f t w i v) := by
  obtain ⟨A,δ,hd,hh⟩ := uniform_row hf hp (rebase_order hs w) (rebase_smooth hc t w) v (w.1 i)
  have hu := (hh _ (Metric.mem_ball_self hd)).2
  obtain ⟨_,_,hd',he'⟩ := column_cont hf hp (rebase_order hs w) v (w.1 i)
  rw [(rate_rows h f t w i v).1,(rate_rows h f t w i v).2]
  constructor
  · exact (abs_int A).mono' hd'.aestronglyMeasurable
      (.of_forall fun z => by simpa only [norm_neg] using (hu z).2.2.1)
  · refine (abs_int A).mono' he'.aestronglyMeasurable (.of_forall fun z => ?_)
    have he := (hu z).2.2.2
    rw [norm_mul,norm_neg,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at he
    exact (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans he

theorem integrate_pair {U V W : ℝ → ℝ} (hu : Integrable U) (hv : Integrable V)
    (a b : ℝ) (h : ∀ z, W z = a*U z+b*V z) :
    ∫ z, W z = a*(∫ z, U z)+b*(∫ z, V z) := by
  rw [funext h,integral_add (hu.const_mul a) (hv.const_mul b),integral_const_mul,
    integral_const_mul]

end Wits.Gaussian.V13.Flow
