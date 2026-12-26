/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14WeightCodes

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Trace Packet
variable {p : Parameters} {T : ℝ → ℝ} {g u z z₀ p₀ A F w r : ℝ}

theorem weight_domain (k : Fin 445) : 0 < weightAt k ∧ weightAt k < 3.01 := by
  obtain ⟨ha,hb⟩ := weights_positive.2 k
  have h₁ : (0:ℝ) < actual68 k := by exact_mod_cast ha
  have h₂ : (100:ℝ)*actual68 k < 301*2^68 := by exact_mod_cast hb
  unfold weightAt
  exact ⟨by positivity,(div_lt_iff₀ (by norm_num)).mpr (by linarith only [h₂])⟩

theorem barrier_A_mono {B : ℝ} (hF : 0 ≤ F) (hA : 0 < A) (hB : A ≤ B) :
    barrier F A ≤ barrier F B := by
  unfold barrier
  apply max_le_max _ le_rfl
  apply sub_le_sub le_rfl
  have hu := max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_right hB hF) 1)
    (le_refl (0:ℝ))
  exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (le_max_right _ _) hu 2)
    (by positivity) (mul_le_mul_of_nonneg_left hB (by norm_num))

theorem trial_decreases (hg : 0 < g) (hp : 0 < p₀)
    {a b : ℝ} (hab : a < b) :
    Trace.trial g p₀ z₀ b < Trace.trial g p₀ z₀ a ∧ -b < -a := by
  refine ⟨?_,neg_lt_neg hab⟩
  unfold Trace.trial
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (add_lt_add_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right hab z₀) hg)) _)

theorem trial_antitone (hg : 0 < g) (hp : 0 < p₀)
    {a b : ℝ} (hab : a ≤ b) (hb : b < 0) :
    barrier (Trace.trial g p₀ z₀ b) (-b) ≤ barrier (Trace.trial g p₀ z₀ a) (-a) := by
  rcases hab.eq_or_lt with e|he
  · rw [e]
  obtain ⟨h₁,h₂⟩ := trial_decreases (z₀:=z₀) hg hp he
  exact (barrier_mono (neg_pos.mpr hb) h₁.le).trans
    (barrier_A_mono (by unfold Trace.trial;positivity) (neg_pos.mpr hb) h₂.le)

theorem phi_increasing {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) :
    φ 0 a ≤ φ 0 b := by
  rw [φ,normalize,normalize,W,W]
  apply mul_le_mul_of_nonneg_left _ norm_pos.le
  exact Real.exp_le_exp.mpr (by nlinarith)

end Wits.Gaussian.V14

