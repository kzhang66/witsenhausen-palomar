/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleNode
public import WitsBenchmark.PracRuleMoved

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Central Local.Numbers
variable {c : Piece} {d : Node}

theorem true_qty (c : Piece) (d : Node) :
    qty c d = weight d * half c/5 * unitFactor * exp (-(loc c d)^2/50) := by
  rw [qty,source_density (by rfl),neg_div,Real.exp_neg]
  ring

theorem mass_enclosure (hc : ValidCell c) (hd : d ∈ nodes) :
    (0 ≤ cents (fixedQty c d) ∧ cents (fixedQty c d) ≤ qty c d) ∧
    qty c d ≤ 1 ∧ qty c d - cents (fixedQty c d) ≤ 10001*unitErr := by
  obtain ⟨ha,hb⟩ := mass_coeff hc hd
  obtain ⟨hr,ht,hk⟩ := raw_bound ha hb (loc_le hc hd)
  obtain ⟨h1,h2⟩ := round_interval (raw (weight d*half c/5) (loc c d))
  rw [true_qty,fixedQty]
  change (0 ≤ snapped _ ∧ snapped _ ≤ _) ∧ _ ∧ _ - snapped _ ≤ _
  refine ⟨⟨round_pos hr,h1.trans ht⟩,?_,?_⟩
  · have hf := precise_constant.1.trans precise_constant.2.1
    have hu := mul_le_mul hb Local.Low.GridBound.unit_upper hf (by norm_num)
    exact (mul_le_of_le_one_right (mul_nonneg ha hf)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (loc c d)]))).trans (hu.trans (by norm_num))
  linarith only [h2,hk]

theorem weight_exact (c : Piece) (d : Node) (f : ℝ → ℝ) :
    weight d*atom c f (abscissa d) =
      qty c d * row 0.04 (R f) (loc c d) (out c d) := by
  unfold atom qty loc out;ring

def fixedPay (c : Piece) (f : ℝ → ℝ) (d : Node) :=
  cents (fixedQty c d)*row 0.04 (R f) (snapped (loc c d)) (snapped (out c d))

theorem single_round (hc : ValidCell c) (hd : d ∈ nodes) (hf : Receiver f) :
    |fixedPay c f d - weight d*atom c f (abscissa d)| ≤ 3*10^9*unitErr := by
  rw [weight_exact,fixedPay]
  have hu : |out c d| ≤ 65 := (small_real hc.2.2.2 _).le
  have hx := loc_le hc hd
  obtain ⟨⟨h0,h1⟩,h2,h3⟩ := mass_enclosure hc hd
  have hh := changed_row hf hx hu
  have hb := bounded_row hf hx hu
  have ht : |cents (fixedQty c d)-qty c d| ≤ 10001*unitErr := by
    rw [abs_of_nonpos (sub_nonpos.mpr h1),neg_sub]
    exact h3
  have he (a b u v : ℝ) : a*u-b*v = a*(u-v)+(a-b)*v := by ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg h0]
  exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (h1.trans h2)).trans hh)
    (mul_le_mul ht hb (abs_nonneg _) (by linarith only [unit_positive]))).trans
      (by linarith only [unit_positive])

end Wits.Gaussian.Reference.Rule
