/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathRoot

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

def narrow (x : ℝ) := Real.exp (-0.66^2*x^2/8)/(1+threshold x/6.16)

def LocalRatio (W : ℝ → ℝ) (C b : ℝ) : Prop :=
  0 < C ∧ ∀ x, |x| ≤ 2.15 →
    C*Real.exp (-b*x)*Real.exp (-x^2/2)*narrow |x| ≤ W x ∧
    W x ≤ C*Real.exp (-b*x)*Real.exp (-x^2/2)

def oriented (W : ℝ → ℝ) (d x : ℝ) := W x*Wits.Variation.P (x+d) (x-d)
def symmetric (W : ℝ → ℝ) (d x : ℝ) := oriented W d x+oriented W d (-x)

variable {W : ℝ → ℝ} {d C b : ℝ}

theorem combine_signs (h : LocalRatio W C b) {x : ℝ} (hx : 0 ≤ x) (hm : x ≤ 2.15) :
    2*C*Real.cosh (b*x)*Real.exp (-x^2/2)*narrow x ≤ W x+W (-x) ∧
    W x+W (-x) ≤ 2*C*Real.cosh (b*x)*Real.exp (-x^2/2) := by
  have hp := h.2 x (by rwa [abs_of_nonneg hx])
  have hn := h.2 (-x) (by rwa [abs_neg,abs_of_nonneg hx])
  simp only [abs_neg,abs_of_nonneg hx,neg_sq,neg_mul_neg,neg_mul,mul_neg,neg_neg] at hp hn
  rw [Real.cosh_eq]
  constructor
  · linarith only [hp.1,hn.1]
  · linarith only [hp.2,hn.2]

theorem symmetric_lower (h : LocalRatio W C b) (hp : ∀ x, 0 < W x) (hd : |d| ≤ 0.33)
    {x : ℝ} (hx : 0 ≤ x) (hm : x ≤ 2.15) :
    2*C*Real.cosh (b*x)*sameTest x ≤ symmetric W d x := by
  have he : symmetric W d x = (W x+W (-x))*Wits.Variation.P (x+d) (x-d) := by
    unfold symmetric oriented Wits.Variation.P;ring
  rw [he]
  have hb : sameP x ≤ Wits.Variation.P (x+d) (x-d) := Wits.Variation.same_cell x d hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (add_pos (hp x) (hp (-x))).le)
  obtain ⟨h₁,h₂⟩ := combine_signs h hx hm
  unfold sameTest testM
  rcases le_total (sameP x) 0 with hl|hl
  · rw [min_eq_left hl,max_eq_right hl,zero_mul,zero_div,add_zero,←mul_assoc]
    exact mul_le_mul_of_nonpos_right h₂ hl
  · rw [min_eq_right hl,max_eq_left hl,zero_add,show (5.5:ℝ)+0.66 = 6.16 by norm_num]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₁ hl)
    unfold narrow;ring

theorem outside (hp : ∀ x, 0 < W x) (hd : |d| ≤ 0.33)
    {x : ℝ} (hx : 2.15 ≤ x) : 0 ≤ symmetric W d x := by
  have he : symmetric W d x = (W x+W (-x))*Wits.Variation.P (x+d) (x-d) := by
    unfold symmetric oriented Wits.Variation.P;ring
  rw [he]
  exact mul_nonneg (add_pos (hp x) (hp (-x))).le
    ((after_root (by linarith : 1.2 ≤ x)).le.trans (Wits.Variation.same_cell x d hd))

end Wits.Gaussian.V13.FixedPath
