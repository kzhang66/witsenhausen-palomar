/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracCost_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

def both (x : ℝ) := side 0 x/2.4+side 1 x

theorem combined (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (d : ℝ) : (d*(98/75))^2 ≤ (2.4*R h 0+R h d)*both (d^2) := by
  have ha := side_mass 0 d
  have hu := side_mass 1 d
  rw [zero_mul] at ha
  rw [one_mul] at hu
  have hi := mix_mass d
  apply energy (by unfold both side off;positivity)
  intro s
  have ht := paired hc hb hg (by norm_num : (0:ℝ)<2.4) (by norm_num : (0:ℝ)<1)
    hi.1 ha.1 hu.1 s
  rw [hi.2,ha.2,hu.2,one_mul,sub_zero] at ht
  unfold both
  apply le_trans _ ht
  exact le_of_eq (by ring)

theorem convex_off (h1 : 0 ≤ α) (h2 : 0 ≤ β) (h3 : α+β = 1)
    (k l r s j x y : ℝ) :
    off k l r s j (α*x+β*y) ≤ α*off k l r s j x + β*off k l r s j y := by
  unfold off
  rw [← mul_assoc α, ← mul_assoc β,← add_mul]
  exact mul_le_mul_of_nonneg_right (convex_exp h1 h2 h3 _ _ _) (by positivity)

theorem convex_side (h1 : 0 ≤ α) (h2 : 0 ≤ β) (h3 : α+β = 1)
    (j x y : ℝ) : side j (α*x+β*y) ≤ α*side j x + β*side j y := by
  unfold side
  linarith only [convex_off h1 h2 h3 2.25 2.25 0.53 0.53 j x y,
    convex_off h1 h2 h3 2.25 6.25 0.53 0.546 j x y,
    convex_off h1 h2 h3 6.25 6.25 0.546 0.546 j x y]

theorem convex_both (h1 : 0 ≤ α) (h2 : 0 ≤ β) (h3 : α+β = 1)
    (x y : ℝ) : both (α*x+β*y) ≤ α*both x + β*both y := by
  unfold both
  rw [show (2.4:ℝ) = 12/5 by norm_num]
  simp only [div_div_eq_mul_div]
  linarith only [convex_side h1 h2 h3 0 x y,convex_side h1 h2 h3 1 x y]

theorem off_check (h0 : 0 < D) (h1 : D^2 ≤ k+l-1) (h2 : 0 ≤ coef k l r s j*x)
    (h3 : coef k l r s j*x ≤ 8) (h4 : ex (coef k l r s j*x) ≤ H*D) :
    off k l r s j x ≤ H := by
  have hs := Real.le_sqrt_of_sq_le h1
  unfold off
  rw [← div_eq_mul_inv]
  exact le_trans (div_le_div₀ ((Real.exp_pos _).le.trans (ex_bound h2 h3))
    (ex_bound h2 h3) h0 hs) ((div_le_iff₀ h0).mpr h4)

end Wits.Gaussian.Local.Low
