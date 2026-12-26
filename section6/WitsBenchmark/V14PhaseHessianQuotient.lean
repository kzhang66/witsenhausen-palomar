/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseHessianScaled
public import WitsBenchmark.V13EndPathKArith

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath
namespace Hessian
open V11 V13.Flow Ellipse
open Reference.Rule (floor_divided)
variable {x a b r t u y z : ℝ}


def dividePositive (d : Parts) (p q : ℕ) : Parts :=
  ⟨d.lp / q,d.ln / p + 1,d.hp / p + 1,d.hn / q⟩

variable {A : Parts} {p q : ℕ}

theorem captures_divide (h : captures A x) (hp : 0 < p) (hl : (p:ℝ) ≤ y) (hh : y ≤ (q:ℝ)) :
    captures (dividePositive A p q) (x/y) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hy := hp'.trans_le hl
  have hq : 0 < q := by exact_mod_cast hy.trans_le hh
  have low {l : ℕ} {z : ℝ} (hz : (l:ℝ) ≤ z) : ((l/q:ℕ):ℝ) ≤ z/y :=
    (div_floor l hq).1.trans (div_le_div₀ ((Nat.cast_nonneg _).trans hz) hz hy hh)
  have high {r : ℕ} {z : ℝ} (hz : z ≤ (r:ℝ)) : z/y ≤ ((r/p:ℕ):ℝ)+1 :=
    (div_le_div₀ (Nat.cast_nonneg _) hz hp' hl).trans (div_floor r hp).2
  have he (z : ℝ) : max (z/y) 0 = max z 0/y := by
    rw [div_eq_mul_inv,div_eq_mul_inv,max_mul_of_nonneg _ _ (inv_pos.mpr hy).le,zero_mul]
  constructor <;> simp only [dividePositive,Nat.cast_add,Nat.cast_one,←neg_div,he]
  · exact low h.lowP
  · exact high h.highP
  · exact low h.lowN
  exact high h.highN

theorem captures_ratio (h : captures A x) (hp : 0 < p) (hl : (p:ℝ) ≤ y)
    (hh : y ≤ (q:ℝ)) (m : ℕ) :
    captures (dividePositive (scalePositive A m m) p q) (x*m/y) :=
  captures_divide (captures_scale h le_rfl le_rfl) hp hl hh

end Hessian
end Wits.Gaussian.V14.Phase
