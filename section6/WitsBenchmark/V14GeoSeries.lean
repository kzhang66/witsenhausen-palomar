/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoTaylor
public import WitsBenchmark.V14GeoArithmetic_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}

def trig (a e : ℝ) (i : ℕ) (x : ℝ) := e^i*sin (a+e*x+i*(Real.pi/2))

theorem trig_d (a e : ℝ) (i : ℕ) (x : ℝ) :
    HasDerivAt (trig a e i) (trig a e (i+1) x) x := by
  unfold trig
  convert (((((hasDerivAt_id' x).const_mul e).const_add a).add_const
    (i*(Real.pi/2))).sin.const_mul (e^i)) using 1
  rw [pow_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc,Real.sin_add_pi_div_two]
  ring

theorem trig_remainder (a e : ℝ) (he : |e| = 1) {x : ℝ} (hx : x ∈ Icc 0 3.15) :
    |sin (a+e*x)-series (trig a e) 40 0 x| < 1/2^90 := by
  have ht (i : ℕ) (t : ℝ) (_ht : t ∈ Icc (0:ℝ) 3.15) :
      trig a e i t ∈ Icc (-1:ℝ) 1 := by
    apply abs_le.mp
    rw [trig,abs_mul,abs_pow,he,one_pow,one_mul]
    exact Real.abs_sin_le_one _
  have h := remainder_bounds (trig a e) (trig_d a e) ht 40 0 hx
  have hb : |error (trig a e) 40 0 x| ≤ limitTerm 1 40 x := by
    exact abs_le.mpr ⟨by simpa only [limitTerm,neg_mul,neg_div] using h.1,h.2⟩
  have hh : (trig a e 0 x) = sin (a+e*x) := by simp [trig]
  rw [error,hh] at hb
  refine lt_of_le_of_lt hb (lt_of_le_of_lt ?_ rounded_arithmetic.2.1)
  rw [limitTerm,one_mul]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 _) (by positivity)

theorem trig_signed (a : ℝ) (hx : |x| ≤ 3.15) :
    |sin (a+x)-series (trig a 1) 40 0 x| < 1/2^90 := by
  rcases le_total 0 x with h|h
  · simpa only [one_mul] using trig_remainder a 1 (by norm_num) ⟨h,(le_abs_self x).trans hx⟩
  have hh := trig_remainder a (-1) (by norm_num)
    (show -x ∈ Icc 0 3.15 from ⟨by linarith,(neg_le_abs x).trans hx⟩)
  have he : series (trig a (-1)) 40 0 (-x) = series (trig a 1) 40 0 x := by
    unfold series
    apply Finset.sum_congr rfl
    intro i _
    simp only [trig,mul_zero,add_zero,one_pow,one_mul,zero_add]
    rw [show -x = -1*x by ring,mul_pow]
    rw [show (-1:ℝ)^i * sin (a+(i:ℝ)*(Real.pi/2)) * ((-1:ℝ)^i*x^i) =
      ((-1:ℝ)^i * (-1:ℝ)^i) * sin (a+(i:ℝ)*(Real.pi/2)) * x^i by ring,
      ← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
  rwa [he,neg_mul_neg,one_mul] at hh

theorem cos_signed (hx : |x| ≤ 3.15) :
    |cos x-series (trig (Real.pi/2) 1) 40 0 x| < 1/2^90 := by
  have hh := trig_signed (Real.pi/2) hx
  rwa [add_comm,Real.sin_add_pi_div_two] at hh

theorem exp_interval (hx : |x| ≤ 320) :
    let t := |x|/2048
    let P := ∑ k ∈ Finset.range 17, t^k/k.factorial
    0 ≤ exp t - P ∧ exp t - P < 1/2^80 ∧ (exp t)^2048 = exp |x| := by
  let f := fun (_i : ℕ) => exp
  have hd (i : ℕ) (t : ℝ) : HasDerivAt (f i) (f (i+1) t) t := Real.hasDerivAt_exp t
  have ht : |x|/2048 ∈ Icc (0:ℝ) (5/32) := ⟨by positivity,by linarith⟩
  have hl (i : ℕ) (t : ℝ) (h : t ∈ Icc (0:ℝ) (5/32)) : f i t ∈ Icc (0:ℝ) 2 := by
    refine ⟨(exp_pos t).le,?_⟩
    have hb := Real.add_one_le_exp (-t)
    rw [Real.exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at hb
    unfold f
    linarith only [hb,mul_le_mul_of_nonneg_right h.2 (exp_pos t).le,exp_pos t]
  have h := remainder_bounds f hd hl 17 0 ht
  simp only [error,series,f,exp_zero,one_mul] at h
  refine ⟨by simpa only [limitTerm,zero_mul,zero_div] using h.1,
    lt_of_le_of_lt h.2 (lt_of_le_of_lt ?_ rounded_arithmetic.1),?_⟩
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 _) (by norm_num)) (by positivity)
  rw [← exp_nat_mul]
  congr 1
  norm_num
  ring

end Wits.Gaussian.V14.Geo
