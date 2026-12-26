/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleSite
public import WitsBenchmark.PracHeight
public import WitsBenchmark.PracBlockChunk_M
public import WitsBenchmark.PracRuleTangent

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1600
variable {a b c d e i j k m n p q r t u v w x y z : ℕ} {dir : Bool}

open Real (exp)

theorem far_exp {x : ℝ} (hx : 18 ≤ x) : exp (-x^2/2) < unitErr := by
  have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (by linarith [Real.exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) 162
  rw [← Real.exp_nat_mul] at hl
  have he : (S:ℝ) < exp (x^2/2) :=
    lt_of_lt_of_le (by norm_num [S] : (S:ℝ) < 2.7^162)
      (hl.trans (Real.exp_le_exp.mpr (by push_cast;nlinarith)))
  rw [neg_div,Real.exp_neg,← one_div,unitErr]
  exact one_div_lt_one_div_of_lt positive he

theorem small_code {a : ℤ} (h : cents a < 1) : a.toNat < unitB := by
  rw [cents,div_lt_iff₀ positive,one_mul] at h
  have hi : a < (S:ℤ) := by exact_mod_cast h
  have hp : 0 < S := by exact_mod_cast positive
  change a.toNat < S
  omega

theorem small_cursor {M : ℤ} {x : ℝ} (hm : 0 ≤ cents M) (hm' : cents M ≤ 1)
    (ha : 0 ≤ x) (hb : x ≤ dx) (n : ℕ) :
    let r := cursor M x n
    (0 ≤ r.1 ∧ r.1.toNat < unitB) ∧ (0 ≤ r.2 ∧ r.2.toNat < unitB) ∧
    (18720 ≤ n → r.1 = 0) := by
  dsimp only
  obtain ⟨⟨hw,hu⟩,⟨hr,hv⟩⟩ := cursor_safe hm ha hb n
  have hp : 0 ≤ unitFactor := precise_constant.1.trans precise_constant.2.1
  have hc : cents M*unitFactor ≤ 0.39895 :=
    (mul_le_of_le_one_left hp hm').trans Local.Low.GridBound.unit_upper
  have hh := (decode_nonneg _).mp hw
  refine ⟨⟨hh,small_code (hu.trans_lt ?_)⟩,⟨(decode_nonneg _).mp hr,small_code (hv.trans_lt ?_)⟩,?_⟩
  · exact ((mul_le_of_le_one_right (mul_nonneg hm hp)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x+n*dx)] : -(x+n*dx)^2/2 ≤ 0))).trans hc).trans_lt
      (by norm_num)
  · rw [ratioR,Real.exp_lt_one_iff,dx]
    have hn : 0 ≤ (n:ℝ) := by positivity
    linarith
  intro hn
  have hn' : (18720:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 18 ≤ x+n*dx := by unfold dx;linarith
  have h0 : cents (cursor M x n).1 < unitErr :=
    (hu.trans (mul_le_of_le_one_left (Real.exp_pos _).le (hc.trans (by norm_num)))).trans_lt (far_exp ht)
  rw [cents,unitErr,div_lt_div_iff_of_pos_right positive] at h0
  have hj : (cursor M x n).1 < 1 := by exact_mod_cast h0
  omega

end Wits.Gaussian.Reference.Rule.Block
