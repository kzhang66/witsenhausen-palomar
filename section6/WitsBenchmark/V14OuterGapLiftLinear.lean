/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapLiftBell_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {l u z y t : ℤ} {d x : ℝ}

def quad (cv : Bool) (x : ℝ) := if cv then x^2-1 else x
def slope (cv : Bool) (d x : ℝ) := if cv then 2*x+d*(x^2-1) else 1+x*d
def marked (x : ℤ) := (x:ℝ)/1000000
def fixedK (x : ℤ) := (x:ℝ)/1000000000000000000
def boosted (cv : Bool) (t d x : ℝ) := quad cv x + t*Real.exp (-(x*d+d^2/2))

theorem sign_bounds {a b k : ℝ} (h : a ≤ d ∧ d ≤ b) :
    min (a*k) (b*k) ≤ d*k ∧ d*k ≤ max (a*k) (b*k) := by
  rcases le_total 0 k with he|he
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right h.1 he),
      le_max_of_le_right (mul_le_mul_of_nonneg_right h.2 he)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right h.2 he),
      le_max_of_le_left (mul_le_mul_of_nonpos_right h.1 he)⟩

def topCoeff (z y : ℤ) (cv : Bool) := if cv then coeff z y cv false else y*1000

theorem coeff_range (cv : Bool) (hx : x ∈ Icc (q z) (q y)) :
    marked (coeff z y cv true) ≤ quad cv x ∧ quad cv x ≤ marked (topCoeff z y cv) := by
  have hh := magnitude hx
  have hi := pow_le_pow_left₀ hh.1 hh.2.1 2
  have hj := pow_le_pow_left₀ (abs_nonneg _) hh.2.2 2
  rw [sq_abs] at hi hj
  cases cv <;> simp only [quad,topCoeff,coeff,Bool.false_eq_true,if_false,if_true,marked]
  · unfold q at hx
    push_cast
    constructor <;> linarith only [hx.1,hx.2]
  · unfold q at hi hj
    push_cast
    constructor <;> linarith only [hi,hj]

theorem linear_range (cv : Bool) (hl : 0 ≤ l) (hd : d ∈ Icc (q l) (q u))
    (hx : x ∈ Icc (q z) (q y)) :
    amount (linear l u z (coeff z y cv true) cv true) ≤ slope cv d x ∧
      slope cv d x ≤ amount (linear l u y (coeff z y cv false) cv false) := by
  have hh := coeff_range cv hx
  have hn : 0 ≤ d := le_trans (by unfold q;positivity) hd.1
  let la := coeff z y cv true
  let ua := topCoeff z y cv
  have hm (a : ℤ) :
      (((min (l*a) (u*a):ℤ):ℝ)/1000000000 ≤ d*marked a ∧
        d*marked a ≤ ((max (l*a) (u*a):ℤ):ℝ)/1000000000) := by
    have h₁ : min (q l*marked a) (q u*marked a) ≤ d*marked a ∧
        d*marked a ≤ max (q l*marked a) (q u*marked a) := sign_bounds hd
    unfold q marked at *
    rw [Int.cast_min,Int.cast_max,Int.cast_mul,Int.cast_mul]
    simpa only [div_mul_div_comm,show (1000:ℝ)*1000000 = 1000000000 by norm_num,
      min_div_div_right (by norm_num : (0:ℝ) ≤ 1000000000),
      max_div_div_right (by norm_num : (0:ℝ) ≤ 1000000000)] using h₁
  have h₁ := (hm la).1.trans (mul_le_mul_of_nonneg_left hh.1 hn)
  have h₂ := (mul_le_mul_of_nonneg_left hh.2 hn).trans (hm ua).2
  dsimp only [la,ua] at h₁ h₂
  cases cv <;> simp only [linear,Bool.false_eq_true,if_false,if_true,slope,quad,amount,
    topCoeff,coeff] at h₁ h₂ ⊢
  · push_cast at h₁ h₂ ⊢
    simp only [←mul_assoc,←min_mul_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1000),
      ←max_mul_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1000)] at h₁ h₂
    constructor <;> linarith only [h₁,h₂]
  · unfold q at hx
    push_cast at h₁ h₂ ⊢
    constructor <;> linarith only [h₁,h₂,hx.1,hx.2]

end Lift
end Gap

end Wits.Gaussian.V14.Outer
