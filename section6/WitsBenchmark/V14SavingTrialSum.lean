/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingTrialLower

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

theorem block_low (m w h i : ℕ) (hw : 0 < w) (hi : i < h) (hh : h ≤ 840) :
    readQ (blockTerm m w h i) ≤ rect14 ((m:ℝ)/10) ((w:ℝ)/two68)
      (zGrid h) (zGrid i) (zGrid (i+1)) := by
  have ha : 0 < 999-i := by omega
  have he : ((999-i:ℕ):ℝ)/200 = -zGrid (i+1) := by
    rw [Nat.cast_sub (by omega : i ≤ 999)]
    unfold zGrid
    push_cast
    ring
  have hv : |zGrid i| ≤ ((1000-i:ℕ):ℝ)/200 := by
    rw [Nat.cast_sub (by omega : i ≤ 1000)]
    have h₀ : (i:ℝ) ≤ 840 := by exact_mod_cast (show i ≤ 840 by omega)
    unfold zGrid
    push_cast
    rw [abs_le]
    constructor <;> linarith
  have ht := barrier_eval (trialLo m w h i) (999-i) ha
  rw [he] at ht
  have hh' := ht.trans (barrier_mono (by rw [← he];positivity) (trial_eval m w h i hw hi))
  have hd := lowerBell (1000-i) hv
  rw [rect14]
  refine le_trans ?_ (mul_le_mul hd (pow_le_pow_left₀ (qnn _) hh' 2)
    (sq_nonneg _) ((qnn _).trans hd))
  unfold blockTerm
  dsimp only
  apply (floor_down _ _ (by unfold Q;positivity)).trans
  push_cast
  unfold readQ
  exact le_of_eq (by ring)

theorem block_eval (f : ℕ → ℕ) (n : ℕ) :
    readQ (blockTotal f n) = ∑ i ∈ Finset.range n,readQ (f i) := by
  induction n with
  | zero => simp [blockTotal,readQ]
  | succ n ih => rw [blockTotal,Finset.sum_range_succ,read_add,ih]

theorem seed {m k w : ℕ} (hw : 0 < w) (a : Fin 109) (hs : trialOK m k w (zCount a)) :
    ((k:ℝ)+1)/100 < traceSum ((m:ℝ)/10) ((w:ℝ)/two68) a := by
  have hB : 2*((k:ℝ)+1)*Q < (blockTotal (blockTerm m w (zCount a)) (zCount a):ℝ) := by
    unfold trialOK at hs
    exact_mod_cast hs
  have hB' : ((k:ℝ)+1)/100 < 1/200*readQ (blockTotal (blockTerm m w (zCount a)) (zCount a)) := by
    have hp := qpos
    unfold readQ
    rw [← mul_div_assoc,lt_div_iff₀ hp]
    linarith only [hB]
  rw [block_eval,Finset.mul_sum] at hB'
  apply hB'.trans_le
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left (block_low _ _ _ _ hw (Finset.mem_range.mp hi) _) (by norm_num)
  unfold zCount
  omega

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
