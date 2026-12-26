/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Wits.BoxTail

@[expose] public section

noncomputable section
namespace Wits.Gaussian.Trial
open TableBound Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

def prec : ℕ := 10^40
def lowC : ℕ := 3989422804014326779 * 10^21
def highC : ℕ := 3989422804014326780 * 10^21
def denom (source : Bool) : ℕ := if source then 2501 else 100000
def den (a : Bool) (j : ℕ) := (2*(denom a)^2)^j*j.factorial
def root (a : Bool) := den a 201 * (403:ℕ).factorial
def num (a d : Bool) (x j : ℕ) :=
  (root a/(den a j * factor d j)) * x^(2*j) * (if d then x else denom a)
def scale (a : Bool) := root a * denom a
def point (a : Bool) (x : ℕ) := (x:ℝ)/denom a

theorem normalizer :
    (lowC:ℝ) ≤ prec*unitFactor ∧ (prec:ℝ)*unitFactor ≤ highC := by
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi)
  have hp : 0 < Real.sqrt (2*Real.pi) := by positivity
  rw [unitFactor,← div_eq_mul_inv]
  constructor
  · rw [le_div_iff₀ hp]
    norm_num only [prec,lowC]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,hs]
    linarith only [Real.pi_lt_d20]
  rw [div_le_iff₀ hp]
  norm_num only [prec,highC]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,hs]
  linarith only [Real.pi_gt_d20]

theorem denom_pos (a : Bool) : 0 < denom a := by cases a <;> decide
theorem prec_pos : 0 < prec := by decide
theorem den_pos (a : Bool) (i : ℕ) : 0 < den a i := by
  have := denom_pos a
  unfold den
  positivity
theorem root_pos (a : Bool) : 0 < root a := Nat.mul_pos (den_pos _ _) (Nat.factorial_pos _)
theorem scale_pos (a : Bool) : 0 < scale a := Nat.mul_pos (root_pos a) (denom_pos a)
theorem point_nn (a : Bool) (x : ℕ) : 0 ≤ point a x := by unfold point; positivity

theorem clears (a d : Bool) {i : ℕ} (hi : i ≤ 201) : den a i * factor d i ∣ root a := by
  apply Nat.mul_dvd_mul
  · exact Nat.mul_dvd_mul (pow_dvd_pow _ hi) (Nat.factorial_dvd_factorial hi)
  cases d
  · exact one_dvd _
  exact Nat.dvd_factorial (by omega : 0 < 2*i+1) (by omega : 2*i+1 ≤ 403)

theorem num_eq (a d : Bool) (x : ℕ) {i : ℕ} (hi : i ≤ 201) :
    (num a d x i:ℝ) = scale a * element d i (point a x) := by
  let u := root a/(den a i * factor d i)
  have he : (root a:ℝ) = (u:ℝ) * den a i * factor d i := by
    exact_mod_cast (by rw [mul_assoc];exact (Nat.div_mul_cancel (clears a d hi)).symm :
      root a = u * den a i * factor d i)
  have hu : 0 < (denom a:ℝ) := by exact_mod_cast denom_pos a
  have hd : (num a d x i:ℝ) =
      (u:ℝ) * (x:ℝ)^(2*i) * (if d then (x:ℝ) else (denom a:ℝ)) := by
    unfold num
    simp only [u,Nat.cast_mul,Nat.cast_pow,apply_ite Nat.cast]
  rw [hd,scale,Nat.cast_mul,he]
  cases d <;> simp only [factor,element,point,baseTerm,den,Bool.false_eq_true,if_true,if_false,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,mul_pow,div_pow,← pow_mul] <;>
    field_simp <;> ring

def positiveSum (a d : Bool) (x : ℕ) := accum (fun i => num a d x (2*i)) 101
def negativeSum (a d : Bool) (x n : ℕ) := accum (fun i => num a d x (2*i+1)) n
def down (a d : Bool) (x : ℕ) := positiveSum a d x - negativeSum a d x 101
def up (a d : Bool) (x : ℕ) := positiveSum a d x - negativeSum a d x 100

theorem lower_taylor (a d : Bool) (x : ℕ) :
    (positiveSum a d x:ℝ) - negativeSum a d x 101 = scale a*approx d 101 (point a x) := by
  rw [positiveSum,negativeSum,accum_eq,accum_eq,approx,mul_sub,Finset.mul_sum,Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => num_eq a d x (by have := mem_range.mp hi;omega)
  exact Finset.sum_congr rfl fun i hi => num_eq a d x (by have := mem_range.mp hi;omega)

theorem int_bounds (a d : Bool) (x : ℕ) :
    (down a d x:ℝ) ≤ scale a*unnorm d (point a x) ∧
    scale a*unnorm d (point a x) ≤ up a d x := by
  have hp : 0 ≤ (scale a:ℝ) := by positivity
  have hl := (approx_bounds d 101 (point_nn a x)).1
  have hh := (approx_bounds d 100 (point_nn a x)).2
  constructor
  · rcases le_total (negativeSum a d x 101) (positiveSum a d x) with h|h
    · rw [down,Nat.cast_sub h,lower_taylor]
      exact mul_le_mul_of_nonneg_left hl hp
    rw [down,Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    exact mul_nonneg hp (unnorm_nn d (point_nn a x))
  have hs : (positiveSum a d x:ℝ)-negativeSum a d x 100 ≤ (up a d x:ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show positiveSum a d x ≤ up a d x + negativeSum a d x 100 by unfold up;omega)
  have he := lower_taylor a d x
  rw [show 101=100+1 by decide, approx_step] at he
  have hn : negativeSum a d x 101 = negativeSum a d x 100 + num a d x 201 := by
    rw [negativeSum,negativeSum,show 101=100+1 by decide,accum]
  rw [hn, Nat.cast_add, num_eq a d x (by decide)] at he
  apply (mul_le_mul_of_nonneg_left hh hp).trans
  linarith only [he,hs]

def lower (a d : Bool) (x : ℕ) := lowC*down a d x/scale a
def upper (a d : Bool) (x : ℕ) := highC*up a d x/scale a + 1

theorem rounded (a d : Bool) (x : ℕ) :
    (lower a d x:ℝ) ≤ (prec:ℝ)*(unitFactor*unnorm d (point a x)) ∧
    (prec:ℝ)*(unitFactor*unnorm d (point a x)) ≤ (upper a d x:ℝ) := by
  have hn := unnorm_nn d (point_nn a x)
  have hs : 0 < (scale a:ℝ) := by exact_mod_cast scale_pos a
  have hp : 0 ≤ (prec:ℝ)*unitFactor := mul_nonneg (by positivity) norm_pos.le
  obtain ⟨h1,h2⟩ := int_bounds a d x
  constructor
  · have hl : (scale a:ℝ)*(lower a d x:ℝ) ≤ lowC*(down a d x:ℝ) := by
      exact_mod_cast Nat.mul_div_le (lowC*down a d x) (scale a)
    apply le_of_mul_le_mul_left _ hs
    apply hl.trans
    exact (mul_le_mul normalizer.1 h1 (by positivity) hp).trans (le_of_eq (by ring))
  have hu : (highC:ℝ)*(up a d x:ℝ) < (upper a d x:ℝ)*scale a := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul (scale_pos a)).mp
      (Nat.lt_succ_self (highC*up a d x/scale a))
  apply le_of_mul_le_mul_right _ hs
  exact le_trans (le_of_eq (by ring : (prec:ℝ)*(unitFactor*unnorm d (point a x))*scale a =
    ((prec:ℝ)*unitFactor)*(scale a*unnorm d (point a x))))
    ((mul_le_mul normalizer.2 h2 (mul_nonneg hs.le hn) (by positivity)).trans hu.le)

end Wits.Gaussian.Trial
