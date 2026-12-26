/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoTablePrice
public import WitsBenchmark.PracPocketWindow

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}

def natDown (x y : ℕ) := x / y
def natUp (x y : ℕ) := x / y + 1

theorem down_bound (x y : ℕ) : (natDown x y:ℝ)*y ≤ x := by
  exact_mod_cast Nat.div_mul_le_self x y

theorem up_bound (x : ℕ) {y : ℕ} (hy : 0 < y) : (x:ℝ) ≤ (natUp x y:ℝ)*y := by
  exact_mod_cast ((Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self (x/y))).le

theorem down_ratio (x y : ℕ) (hy : 0 < y) : (natDown x y:ℝ) ≤ (x:ℝ)/y :=
  (le_div_iff₀ (by positivity : 0 < (y:ℝ))).mpr (down_bound x y)

theorem up_ratio (x y : ℕ) (hy : 0 < y) : (x:ℝ)/y ≤ natUp x y :=
  (div_le_iff₀ (by positivity : 0 < (y:ℝ))).mpr (up_bound x hy)

def repeats : ℕ := 30
def expScale : ℕ := 2*unit^2*2^repeats
def halvePow (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 => let y := halvePow x n; y*y/expScale

def bellUpper (x : ℕ) := natUp (cHigh*expScale) (halvePow (expScale + x*x) repeats)
def bellLower (x : ℕ) := natDown (cLow*halvePow (expScale - x*x) repeats) expScale

theorem expScale_pos : 0 < expScale := by decide
theorem expScale_real : 0 < (expScale:ℝ) := by exact_mod_cast expScale_pos

theorem pow_large (hx : expScale ≤ n) (j : ℕ) : expScale ≤ halvePow n j := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    exact (Nat.le_div_iff_mul_le expScale_pos).mpr (Nat.mul_le_mul ih ih)

theorem power_down (n j : ℕ) :
    (halvePow n j:ℝ)/expScale ≤ ((n:ℝ)/expScale)^(2^j:ℕ) := by
  induction j with
  | zero => simp [halvePow]
  | succ j ih =>
    rw [pow_succ,pow_mul]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) ih 2)
    rw [halvePow,div_le_iff₀ expScale_real]
    apply le_trans (down_ratio _ _ expScale_pos)
    simp only [Nat.cast_mul]
    exact le_of_eq (by field_simp [expScale_real.ne'])

theorem positive_half (n : ℕ) :
    ((expScale+n*n:ℕ):ℝ)/expScale =
      1 + point n ^2/2/(2^repeats:ℕ) := by
  rw [Nat.cast_add,Nat.cast_mul,add_div,div_self expScale_real.ne']
  unfold point expScale
  push_cast
  have h : 0 < (unit:ℝ) := by exact_mod_cast unit_pos
  field_simp

theorem negative_half (n : ℕ) (hn : n*n ≤ expScale) :
    ((expScale-n*n:ℕ):ℝ)/expScale =
      1 + -(point n ^2/2)/(2^repeats:ℕ) := by
  rw [Nat.cast_sub hn,Nat.cast_mul,sub_div,div_self expScale_real.ne']
  have h := positive_half n
  rw [Nat.cast_add,Nat.cast_mul,add_div,div_self expScale_real.ne'] at h
  rw [neg_div,← sub_eq_add_neg]
  linarith only [h]

theorem repeated_exp (hx : 0 ≤ x) (he : x = 1+y/(2^repeats:ℕ)) :
    x^(2^repeats:ℕ) ≤ exp y := by
  have ht : x ≤ exp (y/(2^repeats:ℕ)) := by
    rw [he,add_comm]
    exact Real.add_one_le_exp _
  have hu := pow_le_pow_left₀ hx ht (2^repeats:ℕ)
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity : ((2^repeats:ℕ):ℝ) ≠ 0)] at hu
  exact hu

theorem upper_exp (n : ℕ) :
    (halvePow (expScale+n*n) repeats:ℝ)/expScale ≤ exp (point n ^2/2) :=
  (power_down ..).trans (repeated_exp (by positivity) (positive_half _))

theorem lower_exp (n : ℕ) :
    (halvePow (expScale-n*n) repeats:ℝ)/expScale ≤ exp (-(point n ^2/2)) := by
  rcases le_total (n*n) expScale with h|h
  · exact (power_down ..).trans (repeated_exp (by positivity) (negative_half _ h))
  apply le_trans (power_down ..)
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div,zero_pow (by positivity)]
  exact (exp_pos _).le

theorem bell_bounds (n : ℕ) :
    (bellLower n:ℝ) ≤ (prec:ℝ)*bell (point n) ∧
      (prec:ℝ)*bell (point n) ≤ (bellUpper n:ℝ) := by
  rw [bell_eq,Quad.shape,← mul_assoc]
  have hl := lower_exp n
  have hu := upper_exp n
  have ht := expScale_real
  have hp : 0 ≤ (prec:ℝ)*unitFactor := mul_nonneg (by positivity) norm_pos.le
  constructor
  · refine le_trans (down_ratio _ _ expScale_pos) ?_
    rw [Nat.cast_mul,mul_div_assoc]
    exact mul_le_mul normal_box.1 hl (by positivity) hp
  have he : 0 < halvePow (expScale+n*n) repeats := lt_of_lt_of_le expScale_pos
    (pow_large (Nat.le_add_right _ _) _)
  rw [Real.exp_neg,← div_eq_mul_inv]
  refine le_trans ?_ (up_ratio _ _ he)
  rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  rw [div_le_iff₀ ht] at hu
  rw [Nat.cast_mul]
  exact (mul_le_mul normal_box.2 hu (by positivity) (by positivity)).trans_eq (by ring)

end Wits.Gaussian.V14.Geo
