/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingRounded
public import WitsBenchmark.V14SavingWitness

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price
namespace Acc

theorem q68 : 0 < (two68:ℝ) := by norm_num [two68]
theorem to68 : (two68:ℝ) = 2^68 := by norm_num [two68]

theorem trial_eval (m w h i : ℕ) (hw : 0 < w) (hi : i < h) :
    readQ (trialLo m w h i) ≤ Trace.trial ((m:ℝ)/10) ((w:ℝ)/two68)
      (zGrid h) (zGrid (i+1)) := by
  let j := 1000*m*(h-(i+1))
  have he : exp ((m:ℝ)/10*(zGrid (i+1)-zGrid h)) ≤ readQ (hiE j) := by
    convert (exp_bounds j).2 using 2
    unfold j zGrid
    rw [Nat.cast_mul,Nat.cast_sub hi]
    push_cast
    ring
  have hd : 0 < 10*(w*Q+hiE j*two68) := by unfold Q;positivity
  unfold Trace.trial trialLo
  refine (floor_down _ _ hd).trans ?_
  have hq := qpos
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  have hc := q68
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (add_le_add_right he ((w:ℝ)/two68)))
  push_cast
  unfold readQ
  apply le_of_eq
  field_simp

theorem trunc (m n : ℕ) : ((m-n:ℕ):ℝ) = max ((m:ℝ)-n) 0 := by
  rcases le_total n m with h|h
  · rw [Nat.cast_sub h,max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]

theorem barrier_eval (v a : ℕ) (ha : 0 < a) :
    readQ (barLo v a) ≤ barrier (readQ v) ((a:ℝ)/200) := by
  have hq := qpos
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hu : ((200*Q-a*v:ℕ):ℝ) =
      200*(Q:ℝ)*max (1-(a:ℝ)/200*readQ v) 0 := by
    rw [trunc,mul_max_of_nonneg _ _ (by positivity),mul_zero]
    push_cast
    congr 1
    unfold readQ
    field_simp
  unfold barLo barrier
  dsimp only
  rw [read_sub]
  apply max_le_max _ le_rfl
  apply sub_le_sub le_rfl
  refine le_trans ?_ (floor_up _ _ (by unfold Q;positivity))
  simp only [Nat.cast_mul,hu,Nat.cast_ofNat]
  exact le_of_eq (by field_simp;ring)

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
