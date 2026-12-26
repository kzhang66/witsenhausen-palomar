/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayJet

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Jet
variable {p l z K : ℝ} {P T : ℕ}

theorem higher_normal (h : coord k ≤ |z-x|) : φ x z ≤ unit (largeQuick k) := by
  rw [largeQuick_eq]
  have hn := le_large (x:=0) (y:=coord k) (n:=k) (by rw [sub_zero];rfl)
  refine le_trans ?_ hn
  have he := pow_le_pow_left₀ (by unfold coord; positivity) h 2
  rw [sq_abs] at he
  simp only [φ,gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [he])) (by positivity)

def quotient (P T : ℕ) := Rule.S*P/(P+T)
def excess (P T : ℕ) := quotient P T + 1

theorem unit_pos (n : ℕ) (hn : 0 < n) : 0 < unit n :=
  div_pos (Nat.cast_pos.mpr hn) Rule.positive

theorem quotient_le (P T : ℕ) (h : 0 < unit P + unit T) :
    unit (quotient P T) ≤ unit P / (unit P+unit T) := by
  have hs : 0 < (P:ℝ)+T := by
    rw [unit,unit,←add_div,lt_div_iff₀ Rule.positive,zero_mul] at h
    exact h
  rw [unit,unit,unit,←add_div,div_div_div_cancel_right₀ Rule.positive.ne']
  have hx := div_lower (Rule.S*P) (P+T)
  rw [Nat.cast_add,Nat.cast_mul] at hx
  rw [quotient,div_le_div_iff₀ Rule.positive hs]
  exact hx.trans_eq (mul_comm ..)

theorem le_excess (P T : ℕ) (h : 0 < unit P + unit T) :
    unit P / (unit P+unit T) ≤ unit (excess P T) := by
  have hs : 0 < (P:ℝ)+T := by
    rw [unit,unit,←add_div,lt_div_iff₀ Rule.positive,zero_mul] at h
    exact h
  have hn : 0 < P+T := by exact_mod_cast hs
  have hx : (Rule.S:ℝ)*P ≤ ((P:ℝ)+T)*excess P T := by
    exact_mod_cast (Nat.lt_mul_div_succ (Rule.S*P) hn).le
  rw [unit,unit,←add_div,div_div_div_cancel_right₀ Rule.positive.ne',unit,
    div_le_div_iff₀ hs Rule.positive]
  linarith only [hx]

theorem q_lo (hp : 0 < p) (hl : 0 ≤ l)
    (ha : unit P ≤ K*p) (hb : K*(l*φ x z) ≤ unit T)
    (hu : 0 < unit P+unit T) : unit (quotient P T) ≤ q p l z x := by
  have hc := add_pos_of_pos_of_nonneg hp (mul_nonneg hl (phi_pos x z).le)
  refine (quotient_le _ _ hu).trans ?_
  rw [q,div_le_div_iff₀ hu hc]
  linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg hl (phi_pos x z).le),
    mul_le_mul_of_nonneg_left hb hp.le]

theorem q_hi (hp : 0 < p) (hl : 0 ≤ l) (hx : 0 < K)
    (ha : K*p ≤ unit P) (hb : unit T ≤ K*(l*φ x z)) :
    q p l z x ≤ unit (excess P T) := by
  have hc := add_pos_of_pos_of_nonneg hp (mul_nonneg hl (phi_pos x z).le)
  have hu := add_pos_of_pos_of_nonneg ((mul_pos hx hp).trans_le ha) (unit_nonneg T)
  refine le_trans ?_ (le_excess _ _ hu)
  rw [q,div_le_div_iff₀ hc hu]
  linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg hl (phi_pos x z).le),
    mul_le_mul_of_nonneg_left hb hp.le]

theorem q_pos (hp : 0 < p) (hl : 0 ≤ l) (z x : ℝ) : 0 < q p l z x :=
  div_pos hp (add_pos_of_pos_of_nonneg hp (mul_nonneg hl (phi_pos ..).le))

end Jet
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
