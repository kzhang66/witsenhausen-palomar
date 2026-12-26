/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoTableRows
public import WitsBenchmark.V14GeoSourceBox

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

def smallDens (n : ℕ) := bellLower (500*n)
def minDensity (i j n : ℕ) :=
  min (natDown (prec*smallDens (4*i+j+4*n)) (5*qUpper40 (4*i+j)))
    (natDown (prec*smallDens (r40 i j+4*n)) (5*qUpper40 (r40 i j)))

theorem small_dens (hp : p.σ=5) (m : ℕ) :
    (smallDens m:ℝ) ≤ 5*prec*dens p ((m:ℝ)/40) := by
  have ht := (bell_bounds (500*m)).1
  rw [show 500*m=10*(50*m) by ring,← source_height hp,
    show ((50*m:ℕ):ℝ)/2000 = (m:ℝ)/40 by push_cast;ring] at ht
  unfold smallDens
  rw [show 500*m=10*(50*m) by ring]
  linarith only [ht]

theorem lower_dens (hp : p.σ=5) (hQ : TailOK) (hm : m ≤ 624) (n : ℕ) :
    (natDown (prec*smallDens (m+4*n)) (5*qUpper40 m):ℝ) ≤
      (prec:ℝ)*(dens p (sourceKnot ((m:ℝ)/40) n)/tail p ((m:ℝ)/40)) := by
  have hr := (source_box hp hQ hm).2
  have hn : 0 < qUpper40 m := by unfold qUpper40;omega
  apply le_trans (down_ratio _ _ (by positivity))
  rw [Nat.cast_mul,Nat.cast_mul,mul_div_assoc,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ precision_pos.le
  rw [div_le_div_iff₀ (by positivity) (tpos p _)]
  have ht := small_dens hp (m+4*n)
  rw [show ((m+4*n:ℕ):ℝ)/40 = sourceKnot ((m:ℝ)/40) n by unfold sourceKnot;push_cast;ring] at ht
  linarith only [mul_le_mul_of_nonneg_right ht (tpos p ((m:ℝ)/40)).le,
    mul_le_mul_of_nonneg_right hr
      (show 0 ≤ dens p (sourceKnot ((m:ℝ)/40) n) from gaussianPDFReal_nonneg ..)]

theorem min_density (hp : p.σ=5) (hQ : TailOK) (hi : i ≤ 113) (hj : j ≤ 167) (n : ℕ) :
    (minDensity i j n:ℝ) ≤ (prec:ℝ)*minRatio p (rLeft i j) (rRight i j) n := by
  have h1 := lower_dens hp hQ (by omega : 4*i+j ≤ 624) n
  have h2 := lower_dens hp hQ (cap40 hi hj) n
  rw [show ((4*i+j:ℕ):ℝ)/40 = rLeft i j by unfold rLeft;push_cast;ring] at h1
  rw [r40_eq] at h2
  rw [minDensity,Nat.cast_min,minRatio,mul_min_of_nonneg _ _ precision_pos.le]
  exact min_le_min h1 h2

def cSquare (n : ℕ) := (18973665*42-20000000*n)^2
def fSquare (j n : ℕ) := 22500000000000*(332-(j+1)-4*n)^2
def sourceAdjust (n : ℕ) := if n=0 then 977 else if n=80 then 1000 else 2000

theorem c_lower (n : ℕ) : (cSquare n:ℝ) ≤ 10^18*cutValues n := by
  have he : (0.18973665:ℝ) ≤ sqrt 0.036 := by apply Real.le_sqrt_of_sq_le;norm_num
  unfold cSquare cutValues
  rw [Nat.cast_pow,show (10:ℝ)^18 = (10^9:ℝ)^2 by norm_num,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rcases le_total (20000000*n) (18973665*42) with h|h
  · rw [Nat.cast_sub h]
    push_cast
    linarith only [he,le_max_left (sqrt 0.036*4.2-0.2*((n:ℝ)*0.1)) 0]
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
  exact mul_nonneg (by norm_num) (le_max_right _ _)

theorem f_lower (j n : ℕ) : (fSquare j n:ℝ) ≤ 10^18*farValues j n := by
  unfold fSquare farValues
  rw [Nat.cast_mul,Nat.cast_pow,Nat.sub_sub]
  rcases le_total (j+1+4*n) 332 with h|h
  · rw [Nat.cast_sub h]
    have ht : (j:ℝ)+1+4*n ≤ 332 := by exact_mod_cast h
    rw [max_eq_left (by linarith)]
    push_cast
    exact le_of_eq (by ring)
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_pow (by norm_num),mul_zero]
  positivity

end Wits.Gaussian.V14.Geo
