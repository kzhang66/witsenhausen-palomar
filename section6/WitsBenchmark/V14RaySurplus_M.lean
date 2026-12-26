/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14RayWindow

@[expose] public section

/-! ### V14RaySurplus -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Jet
variable {a b l r p n T Q U V : ℕ} {z w : ℝ}

def fwd (a r : ℕ) := 18 * qLo a r * (a-r)^2
def rev (b l : ℕ) := Rule.S * (9*(b-l)^2 + 9*10^8 + 40000*(b-l))
def gain (a b l r : ℕ) := smallQuick (b-l) * qLo a r ^2 * (fwd a r - rev b l)
def loss (a b l r : ℕ) := largeQuick (a-r) * qHi b l ^2 * (rev b l - fwd a r)
def Kden := (Rule.S:ℝ)^4 * 10^8

theorem den_pos : 0 < Kden := by
  have hs := Rule.positive
  unfold Kden
  positivity

theorem signed (ht : unit T ≤ t) (hu : t ≤ unit U)
    (hq : unit Q ≤ w) (hv : w ≤ unit V)
    (hg : ((p:ℝ)-n)/((Rule.S:ℝ)*10^8) ≤ 18*w*d^2-9*d^2-9-4*d) :
    (↑(T*Q^2*(p-n):ℕ):ℝ) - ↑(U*V^2*(n-p):ℕ) ≤ Kden * signal d t w := by
  have hw := (unit_nonneg _).trans hq
  have hs := Rule.positive
  have hx := mul_le_mul_of_nonneg_left hg (mul_nonneg ((unit_nonneg _).trans ht) (sq_nonneg w))
  unfold signal
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx den_pos.le)
  rcases le_total p n with h|h
  · have h₁ := mul_le_mul hu (pow_le_pow_left₀ hw hv 2) (sq_nonneg _) (unit_nonneg _)
    have h₂ : (p:ℝ)-n ≤ 0 := sub_nonpos.mpr (Nat.cast_le.mpr h)
    have h₃ := mul_le_mul_of_nonpos_right h₁ (div_nonpos_of_nonpos_of_nonneg h₂
      (by positivity : (0:ℝ) ≤ (Rule.S:ℝ)*10^8))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ den_pos.le)
    rw [Nat.sub_eq_zero_of_le h,Nat.mul_zero,Nat.cast_zero,Nat.cast_mul,Nat.cast_sub h,
      Nat.cast_mul,Nat.cast_pow]
    exact le_of_eq (by unfold Kden unit;field_simp;ring)
  have h₁ := mul_le_mul ht (pow_le_pow_left₀ (unit_nonneg _) hq 2) (sq_nonneg _)
    ((unit_nonneg _).trans ht)
  have h₂ : 0 ≤ (p:ℝ)-n := sub_nonneg.mpr (Nat.cast_le.mpr h)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (div_nonneg h₂
    (by positivity : (0:ℝ) ≤ (Rule.S:ℝ)*10^8))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ den_pos.le)
  rw [Nat.sub_eq_zero_of_le h,Nat.mul_zero,Nat.cast_zero,Nat.cast_mul,Nat.cast_sub h,
    Nat.cast_mul,Nat.cast_pow]
  exact le_of_eq (by unfold Kden unit;field_simp;ring)

theorem gap (h : Panel a b l r x z) (hq : unit (qLo a r) ≤ w) :
    ((fwd a r:ℝ)-rev b l)/((Rule.S:ℝ)*10^8) ≤
    18*w*(x-z)^2-9*(x-z)^2-9-4*(x-z) := by
  have hs := Rule.positive
  have he : ((fwd a r:ℝ)-rev b l)/((Rule.S:ℝ)*10^8) =
      18*unit (qLo a r)*(coord (a-r))^2-9*(coord (b-l))^2-9-4*coord (b-l) := by
    unfold fwd rev unit coord
    push_cast
    field_simp
    ring
  have hm := distance h
  have hl : 0 ≤ coord (a-r) := by unfold coord;positivity
  have h₁ := mul_le_mul hq (pow_le_pow_left₀ hl hm.1 2) (sq_nonneg _)
    ((unit_nonneg _).trans hq)
  rw [he]
  linarith only [h₁,pow_le_pow_left₀ (hl.trans hm.1) hm.2 2,hm.2]

theorem rect_bound (h : Panel a b l r x z) (i : Bool) (hm : m ≤ 9) :
    (gain a b l r:ℝ)-loss a b l r ≤
    Kden * signal (x-z) (φ x z) (q (density i z) (amount (10*m)) z x) := by
  have ht := t_bounds h
  have hq := q_bounds h i hm
  exact signed ht.1 ht.2 hq.1 hq.2 (gap h hq.1)
end Jet
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end

/-! ### V14RayTightRate -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Jet
variable {T P R : ℕ}

def whole (T P R : ℕ) := T*P/(P+R*T)
def ceil (T P R : ℕ) := whole T P R + 1

theorem rate_le {u v : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hl : 0 ≤ t) (ha : x ≤ u) (hb : y ≤ v) : rate x y t ≤ rate u v t := by
  have hz := hy.trans_le hb
  have hw := hx.trans ha
  rw [rate,rate,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg hy.le hz.le),
    mul_le_mul_of_nonneg_right hb (mul_nonneg hl (mul_nonneg hx hw))]

theorem whole_le (hx : 0 < x) (hy : 0 < y) (R : ℕ)
    (ha : unit T ≤ x) (hb : unit P ≤ y) :
    unit (whole T P R) ≤ rate x y R := by
  by_cases hp : P = 0
  · rw [hp]
    simp only [whole,mul_zero,Nat.zero_div,unit,Nat.cast_zero,zero_div]
    exact (fraction hx hx hy (by positivity)).1
  have hh : 0 < unit P := unit_pos _ (Nat.pos_of_ne_zero hp)
  refine le_trans ?_ (rate_le (unit_nonneg T) hh (Nat.cast_nonneg R) ha hb)
  have hk := div_lower (T*P) (P+R*T)
  rw [Nat.cast_add,Nat.cast_mul R,Nat.cast_mul T] at hk
  have hd := add_pos_of_pos_of_nonneg hh (mul_nonneg (Nat.cast_nonneg (α:=ℝ) R) (unit_nonneg T))
  rw [unit,rate,div_le_div_iff₀ Rule.positive hd]
  have hs := Rule.positive
  unfold unit whole
  convert div_le_div_of_nonneg_right hk Rule.positive.le using 1 <;> field_simp
  all_goals ring

theorem le_ceil (hx : 0 < x) (hy : 0 < y) (R : ℕ)
    (ha : x ≤ unit T) (hb : y ≤ unit P) :
    rate x y R ≤ unit (ceil T P R) := by
  have hh := hy.trans_le hb
  refine (rate_le hx.le hy (Nat.cast_nonneg R) ha hb).trans ?_
  have hd := add_pos_of_pos_of_nonneg hh (mul_nonneg (Nat.cast_nonneg (α:=ℝ) R) (unit_nonneg T))
  have hp : 0 < P := Nat.pos_of_ne_zero (fun hp => by rw [hp] at hh;norm_num [unit] at hh)
  have hn : 0 < P+R*T := by omega
  have hk : (T:ℝ)*P ≤ ((P:ℝ)+R*T)*ceil T P R := by
    exact_mod_cast (Nat.lt_mul_div_succ (T*P) hn).le
  rw [show unit (ceil T P R) = (ceil T P R:ℝ)/Rule.S from rfl,rate,div_le_div_iff₀ hd Rule.positive]
  have hs := Rule.positive
  unfold unit
  convert div_le_div_of_nonneg_right hk Rule.positive.le using 1 <;> field_simp
  all_goals ring

theorem rate_scaled (m : ℕ) (x z : ℝ) (i : Bool) :
    rate (φ x z) (10^33*density i z) (raw (10*m)) =
    h (density i z) (amount (10*m)) z x := by
  have hp := pos i z
  have ht := phi_pos x z
  have hs : 0 < 10^33*density i z + raw (10*m)*φ x z := by positivity
  have hl : 0 < density i z + (raw (10*m):ℝ)/10^33 * φ x z := by positivity
  unfold rate h q amount
  field_simp

end Jet
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end
