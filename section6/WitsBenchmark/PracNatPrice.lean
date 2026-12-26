/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracOrdTest
public import WitsBenchmark.PracPriceExact

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Route
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

theorem twice_floor (a b c d : ℕ) (hc : 0 < c) (hd : 0 < d) :
    ((((a+b/c)/d:ℕ):ℤ)) = ⌊((a:ℝ)+(b:ℝ)/c)/d⌋ := by
  have hh := Numbers.division b c hc
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hi : ((a+b/c)/d)*d ≤ a+b/c := Nat.div_mul_le_self _ _
  have hj : a+b/c+1 ≤ ((a+b/c)/d+1)*d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  symm
  rw [Int.floor_eq_iff,le_div_iff₀ hp,div_lt_iff₀ hp,Int.cast_natCast]
  refine ⟨le_trans ?_ (add_le_add le_rfl hh.1),?_⟩
  · exact_mod_cast hi
  have hv : (a:ℝ)+(↑(b/c):ℝ)+1 ≤ ((↑((a+b/c)/d):ℝ)+1)*d := by exact_mod_cast hj
  linarith only [hv,hh.2]

def tabCharge (p q i u v : ℕ) :=
  (p*u+((65536*q-p*i^2)*(v-u))/((i+1)^2-i^2))/10^8

theorem exact_charge (p q i u v : ℕ) (hp : q ≤ p) (hu : u ≤ v) (hd : p*i^2 ≤ 65536*q)
    {Y : ℕ → ℝ} (h1 : Y i = u) (h2 : Y (i+1) = v) :
    (tabCharge p q i u v : ℤ) = Price Y i p q := by
  have hh : i^2 < (i+1)^2 := pow_lt_pow_left₀ (Nat.lt_succ_self i) (by omega) (by decide)
  rw [tabCharge,twice_floor _ _ _ _ (Nat.sub_pos_of_lt hh) (by decide),Price,
    max_eq_left (by exact_mod_cast hp : (q:ℝ) ≤ p),min_eq_right (by exact_mod_cast hp : (q:ℝ) ≤ p)]
  rw [fee_lower,gradient,h1,h2,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hd,Nat.cast_sub hu,
    Nat.cast_sub hh.le,axis,axis]
  push_cast
  congr 1
  ring

theorem same_end (p q y : ℕ) (hp : q = p) {Y : ℕ → ℝ} (hy : Y 256 = y) :
    ((p*y/10^8:ℕ):ℤ) = Price Y 255 p q := by
  subst q
  have hh := twice_floor (p*y) 0 1 (10^8) (by decide) (by decide)
  rw [Nat.zero_div,add_zero,Nat.cast_zero,zero_div,add_zero,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat] at hh
  rw [hh,Price,max_self,min_self,fee_upper,show (255:ℕ)+1=256 by decide,hy,axis]
  norm_num;congr 1;ring

end Wits.Gaussian.Local.Route
