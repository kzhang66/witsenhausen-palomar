/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathXCuts_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


open EqualMix (up down_le up_le exp_base)
def acc : ℕ := 2^192
def denominator (d : ℕ) := d*2^80
def twoSided (m d : ℕ) : ℕ → ℕ × ℕ
  | 0 => ((denominator d-m)*acc/denominator d,
      up (denominator d*acc) (denominator d+m))
  | n+1 => let z := twoSided m d n; (z.1^2/acc,up (z.2^2) acc)

theorem acc_pos : 0 < acc := by decide
theorem acc_real : 0 < (acc:ℝ) := Nat.cast_pos.mpr acc_pos

theorem next_square {l h : ℕ} {z : ℝ} (hl : (l:ℝ)/acc ≤ z) (hh : z ≤ (h:ℝ)/acc) :
    ((l^2/acc:ℕ):ℝ)/acc ≤ z^2 ∧ z^2 ≤ (up (h^2) acc:ℝ)/acc := by
  have hn : 0 ≤ (l:ℝ)/acc := div_nonneg (by positivity) acc_real.le
  have hu := down_le (l^2) acc_pos
  have hv := up_le (h^2) acc_pos
  rw [Nat.cast_pow] at hu hv
  refine ⟨(div_le_div_of_nonneg_right hu acc_real.le).trans ?_,le_trans ?_
    (div_le_div_of_nonneg_right hv acc_real.le)⟩
  · convert pow_le_pow_left₀ hn hl 2 using 1; ring
  · convert pow_le_pow_left₀ (hn.trans hl) hh 2 using 1; ring

theorem first_enclosure {m d : ℕ} (hm : m < denominator d) :
    ((twoSided m d 0).1:ℝ)/acc ≤ Real.exp (-((m:ℝ)/denominator d)) ∧
    Real.exp (-((m:ℝ)/denominator d)) ≤ ((twoSided m d 0).2:ℝ)/acc := by
  have hd := Nat.zero_lt_of_lt hm
  have hp : 0 < (denominator d:ℝ) := Nat.cast_pos.mpr hd
  have ha := acc_real
  have hh := exp_base (show 0 ≤ (m:ℝ)/denominator d by positivity)
  have hl := down_le ((denominator d-m)*acc) hd
  have hu := up_le (denominator d*acc) (Nat.add_pos_left hd m)
  rw [Nat.cast_mul,Nat.cast_sub hm.le] at hl
  rw [Nat.cast_mul,Nat.cast_add] at hu
  refine ⟨(div_le_div_of_nonneg_right hl ha.le).trans (le_trans (le_of_eq ?_) hh.1),
    hh.2.trans (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hu ha.le))⟩
  · field_simp;try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply];ring
  · rw [←one_div];field_simp

theorem exp_two_sided {m d : ℕ} (hm : m < denominator d) (n : ℕ) :
    ((twoSided m d n).1:ℝ)/acc ≤ Real.exp (2^n*(-((m:ℝ)/denominator d))) ∧
    Real.exp (2^n*(-((m:ℝ)/denominator d))) ≤ ((twoSided m d n).2:ℝ)/acc := by
  induction n with
  | zero => simpa using first_enclosure hm
  | succ n ih =>
    rw [show (2:ℝ)^(n+1)*(-((m:ℝ)/denominator d)) = 2^n*(-((m:ℝ)/denominator d))+
      2^n*(-((m:ℝ)/denominator d)) by ring,Real.exp_add,←sq]
    exact next_square ih.1 ih.2

end Wits.Gaussian.V13.FixedPath
