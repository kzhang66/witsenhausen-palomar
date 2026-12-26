/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracDenominator
public import WitsBenchmark.PracPriceExact

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 6000
def cell (A B D j f : ℕ) := unit*f*(j*j)/(A*(j*j)+D*D*B)

variable {A B D j : ℕ}

theorem cell_round (hp : 0 < amount A) (hd : 0 < D) (hj : 0 < j) (f B : ℕ) :
    amount (cell A B D j f) ≤ amount f/(amount A+amount B/((j:ℝ)/D)^2) := by
  have hu := unit_r
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hd' : (0:ℝ) < D := by exact_mod_cast hd
  have hm : 0 < A := by
    by_contra! h
    have hx := Nat.eq_zero_of_le_zero h
    simp [amount,hx] at hp
  have h1 := (Numbers.division (unit*f*(j*j)) (A*(j*j)+D*D*B) (by positivity)).1
  unfold amount cell
  refine le_trans (div_le_div_of_nonneg_right h1 hu.le) (le_of_eq ?_)
  push_cast
  have ha : (0:ℝ) < A := by exact_mod_cast hm
  field_simp

theorem reduced_ordinate (hx : 0 < x) (hy : 0 < y) (hq : 0 < d) (k l r : ℝ) :
    ordinate k x (d*y) l r =
      (r-l)*unitFactor*k^3/(av k x l r+av k y (1-l) (1-r)/d) := by
  have he : den k l x (d*y)+den k r x (d*y) =
      2*(av k x l r+av k y (1-l) (1-r)/d) := by
    unfold den av
    field_simp;ring
  rw [ordinate,he,mul_assoc 2 unitFactor (k^3),mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)];ring

theorem term_safe (hx : 0 < x) (hy : 0 < y) (hd : 0 < D) (hj : 0 < j)
    (hk : 0 ≤ k) (hl : l ≤ r) (f : ℕ) (hf : amount f ≤ e)
    (ha : av k x l r ≤ amount A)
    (hb : av k y (1-l) (1-r) ≤ amount B) :
    (r-l)*rho*k^3*amount (cell A B D j f) ≤
      e*ordinate k x (((j:ℝ)/D)^2*y) l r := by
  have hq : 0 < ((j:ℝ)/D)^2 := by positivity
  have hp := (av_pos hx _ _ _).trans_le ha
  have h1 := add_le_add ha (div_le_div_of_nonneg_right hb hq.le)
  have hv := add_pos (av_pos hx k l r) (div_pos (av_pos hy k (1-l) (1-r)) hq)
  have h2 := (cell_round hp hd hj f B).trans (div_le_div_of_nonneg_left (amount_nonneg f) hv h1)
  have h3 := h2.trans (div_le_div_of_nonneg_right hf hv.le)
  have h4 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left normal_lower.2 (sub_nonneg.mpr hl)) (pow_nonneg hk 3)
  have h5 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) norm_pos.le) (pow_nonneg hk 3)
  rw [reduced_ordinate hx hy hq]
  exact (mul_le_mul h4 h3 (amount_nonneg _) h5).trans (le_of_eq (by ring))

end Wits.Gaussian.Local.Table
