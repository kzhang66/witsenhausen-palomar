/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoHatCode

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

def low2000 (n : ℕ) := (leftQ (10*n)).toNat
def up2000 (n : ℕ) := (rightQ (10*n)).toNat

theorem perturbed_tail (hp : p.σ=5) (n : ℕ) :
    (low2000 n:ℝ) ≤ (prec:ℝ)*tail p ((n:ℝ)/2000) ∧
      (prec:ℝ)*tail p ((n:ℝ)/2000) ≤ up2000 n := by
  have h0 := mul_nonneg precision_pos.le (tpos p ((n:ℝ)/2000)).le
  rw [source_tail hp] at h0 ⊢
  obtain ⟨hl,hu⟩ := Q_right (10*n)
  rw [TableBound.P,Int.cast_natCast] at hl hu
  unfold low2000 up2000
  constructor
  · by_cases h : 0 ≤ leftQ (10*n)
    · rw [← Int.cast_natCast,Int.toNat_of_nonneg h]
      exact hl
    rw [Int.toNat_of_nonpos (le_of_not_ge h),Nat.cast_zero]
    exact h0
  have h : 0 ≤ rightQ (10*n) := by exact_mod_cast h0.trans hu
  exact hu.trans_eq (by exact_mod_cast (Int.toNat_of_nonneg h).symm)

theorem perturbed_dens (hp : p.σ=5) (n : ℕ) :
    (bellLower (10*n):ℝ) ≤ 5*prec*dens p ((n:ℝ)/2000) ∧
    5*prec*dens p ((n:ℝ)/2000) ≤ bellUpper (10*n) := by
  rw [mul_comm 5,mul_assoc,source_height hp]
  exact bell_bounds _

theorem sub_ceil (i j : ℕ) : (i:ℝ)-j ≤ ((i-j:ℕ):ℝ) := by
  rcases le_total j i with h|h
  · rw [Nat.cast_sub h]
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
  exact sub_nonpos.mpr (Nat.cast_le.mpr h)

def sqScaled (n : ℕ) := 100000000+n*n
def feeR (w : ℕ) := sqScaled w*up2000 w - 10000*w*bellLower (10*w)
def feeL (h w : ℕ) :=
  sqScaled w*(qUpper40 h-low2000 w) + 10000*w*bellUpper (10*w) -
    10000*(2*w-50*h)*smallDens h

theorem charge_r (hp : p.σ=5) (hw : a+b=(n:ℝ)/2000) :
    4000000*prec*(tail p a * rightEffort p a b) ≤ (feeR n:ℝ) := by
  have ht := mul_le_mul_of_nonneg_left (perturbed_tail hp n).2
    (show 0 ≤ (100000000:ℝ)+n*n by positivity)
  have hd := mul_le_mul_of_nonneg_left (perturbed_dens hp n).1
    (Nat.cast_nonneg (α:=ℝ) n)
  rw [rightEffort,mul_div_cancel₀ _ (tpos p _).ne',hw,feeR]
  apply le_trans _ (sub_ceil _ _)
  unfold sqScaled
  push_cast
  linarith only [ht,hd]

theorem charge_l (hp : p.σ=5) (hQ : TailOK) (hm : m ≤ 624)
    (hw : (m:ℝ)/40+b=(n:ℝ)/2000) (hb : 50*m ≤ 2*n) :
    4000000*prec*(tail p ((m:ℝ)/40) * leftEffort p ((m:ℝ)/40) b) ≤ (feeL m n:ℝ) := by
  let a := (m:ℝ)/40
  have h0 : (50:ℝ)*m ≤ 2*n := by exact_mod_cast hb
  have ht := sub_le_sub (source_box hp hQ hm).2 (perturbed_tail hp n).1
  have h1 := mul_le_mul_of_nonneg_left (ht.trans (sub_ceil _ _))
    (show 0 ≤ (100000000:ℝ)+n*n by positivity)
  have h2 := mul_le_mul_of_nonneg_left (perturbed_dens hp n).2
    (Nat.cast_nonneg (α:=ℝ) n)
  have h3 := mul_le_mul_of_nonneg_left (small_dens hp m) (sub_nonneg.mpr h0)
  have hv : tail p a * leftEffort p a b =
      (25+(a+b)^2)*(tail p a-tail p (a+b)) +
      25*(a+b)*dens p (a+b) - 25*(2*(a+b)-a)*dens p a := by
    unfold leftEffort rightEffort
    dsimp only
    field_simp [(tpos p a).ne']
    ring
  change 4000000*prec*(tail p a*leftEffort p a b) ≤ _
  rw [hv,feeL]
  apply le_trans _ (sub_ceil _ _)
  unfold sqScaled a
  rw [hw]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hb,Nat.cast_ofNat]
  linarith only [h1,h2,h3]

def priceEffort (h w : ℕ) := natUp (tableBase*w) (100000000*qLower40 h)

theorem round_charge (hp : p.σ=5) (hQ : TailOK) (hm : m ≤ 624)
    (hf : 4000000*prec*(tail p ((m:ℝ)/40)*x) ≤ (n:ℝ)) :
    tableBase*(0.04*x) ≤ (priceEffort m n:ℝ) := by
  have hh := (tail_bitmap hQ hm).1
  have hu := up_bound (tableBase*n) (by positivity : 0 < 100000000*qLower40 m)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at hu
  have hv := mul_le_mul_of_nonneg_left (source_box hp hQ hm).1
    (Nat.cast_nonneg (α:=ℝ) (priceEffort m n))
  have he := mul_le_mul_of_nonneg_left hf tableBase_pos.le
  apply le_of_mul_le_mul_left _ (mul_pos precision_pos (tpos p ((m:ℝ)/40)))
  unfold priceEffort at *
  linarith only [he,hu,hv]

end Wits.Gaussian.V14.Geo
