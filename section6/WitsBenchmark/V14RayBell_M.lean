/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14RayCode
public import WitsBenchmark.V14RayInterpolate

@[expose] public section

/-! ### V14RayBell -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}

def unit (n : ℕ) : ℝ := (n:ℝ)/Rule.S
def power : ℕ → ℕ → ℕ
  | 0, a => a
  | r+1, a => power r (a*a/Rule.S)
def stepSize (n : ℕ) := Rule.S*n^2/(200000000*2^120)
def up (n : ℕ) := power 120 (Rule.S+stepSize n)
def down (n : ℕ) := power 120 (Rule.S-(stepSize n+1))
def small (n : ℕ) := Rule.C * down n / Rule.S
def large (n : ℕ) := (Rule.C+2) * Rule.S / up n + 1

theorem unit_nonneg (n : ℕ) : 0 ≤ unit n := div_nonneg (by positivity) Rule.positive.le
theorem div_lower (n k : ℕ) : ((n/k:ℕ):ℝ) * k ≤ (n:ℝ) := by
  exact_mod_cast Nat.div_mul_le_self n k

theorem step_mul (m n : ℕ) : unit (m*n/Rule.S) ≤ unit m * unit n := by
  have h := div_lower (m*n) Rule.S
  rw [Nat.cast_mul] at h
  unfold unit
  rw [div_mul_div_comm,←div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ Rule.positive).mpr h) Rule.positive.le

theorem powered (n k : ℕ) : unit (power k n) ≤ unit n ^ (2^k) := by
  induction k generalizing n with
  | zero => simp [power]
  | succ k ih =>
    rw [power,pow_succ',pow_mul]
    refine (ih _).trans (pow_le_pow_left₀ (unit_nonneg _) ?_ _)
    rw [sq]
    exact step_mul _ _

theorem up_pos (n : ℕ) : 0 < up n := by
  have h (m k : ℕ) (hm : Rule.S ≤ m) : Rule.S ≤ power k m := by
    induction k generalizing m with
    | zero => exact hm
    | succ k ih =>
      rw [power]
      exact ih _ ((Nat.le_div_iff_mul_le (by decide : 0 < Rule.S)).mpr (Nat.mul_le_mul hm hm))
  exact lt_of_lt_of_le (by decide : 0 < Rule.S) (h _ _ (Nat.le_add_right ..))

def square (n : ℕ) := ((n:ℝ)/10000)^2/2

theorem up_le (n : ℕ) : unit (up n) ≤ Real.exp (square n) := by
  have h : unit (Rule.S+stepSize n) ≤ Real.exp (square n / 2^120) := by
    have hx : (stepSize n:ℝ) * (200000000*2^120:ℝ) ≤ (Rule.S:ℝ) * (n:ℝ)^2 := by
      exact_mod_cast Nat.div_mul_le_self (Rule.S*n^2) (200000000*2^120)
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [unit,div_le_iff₀ Rule.positive,Nat.cast_add,square]
    linarith only [hx]
  refine (powered _ _).trans ((pow_le_pow_left₀ (unit_nonneg _) h _).trans ?_)
  rw [←Real.exp_nat_mul]
  push_cast
  exact le_of_eq (by congr 1; ring)

theorem down_le (n : ℕ) : unit (down n) ≤ Real.exp (-square n) := by
  have h : unit (Rule.S-(stepSize n+1)) ≤ Real.exp (-square n / 2^120) := by
    by_cases hle : stepSize n+1 ≤ Rule.S
    · have hx : (Rule.S:ℝ) * (n:ℝ)^2 < (200000000*2^120:ℝ) * ↑(stepSize n+1:ℕ) := by
        exact_mod_cast Nat.lt_mul_div_succ (Rule.S*n^2) (by decide : 0 < 200000000*2^120)
      refine le_trans ?_ (Real.add_one_le_exp _)
      rw [unit,div_le_iff₀ Rule.positive,Nat.cast_sub hle,square]
      linarith only [hx]
    rw [unit,Nat.sub_eq_zero_of_le (le_of_not_ge hle),Nat.cast_zero,zero_div]
    exact (Real.exp_pos _).le
  refine (powered _ _).trans ((pow_le_pow_left₀ (unit_nonneg _) h _).trans ?_)
  rw [←Real.exp_nat_mul]
  push_cast
  exact le_of_eq (by congr 1; ring)

theorem normal (h : (y-x)^2 = ((n:ℝ)/10000)^2) :
    φ x y = unitFactor * Real.exp (-square n) := by
  simp only [φ,gaussianPDFReal_def,NNReal.coe_one,unitFactor,square,h,mul_one,neg_div]

theorem small_le (h : (y-x)^2 = ((n:ℝ)/10000)^2) : unit (small n) ≤ φ x y := by
  rw [normal h]
  obtain ⟨ha,hb,_⟩ := Rule.precise_constant
  exact (step_mul _ _).trans (mul_le_mul hb (down_le _) (unit_nonneg _) (ha.trans hb))

theorem le_large (h : (y-x)^2 = ((n:ℝ)/10000)^2) : φ x y ≤ unit (large n) := by
  have hp : (0:ℝ) < up n := by exact_mod_cast up_pos n
  have hu : unitFactor ≤ ((Rule.C:ℝ)+2)/Rule.S := by
    refine Rule.precise_constant.2.2.trans ?_
    unfold Rule.unitErr
    exact le_of_eq (by ring)
  have he : ((Rule.C:ℝ)+2)*Rule.S ≤ (up n:ℝ)*large n := by
    exact_mod_cast (Nat.lt_mul_div_succ ((Rule.C+2)*Rule.S) (up_pos n)).le
  rw [normal h,Real.exp_neg,←div_eq_mul_inv]
  refine (div_le_div_of_nonneg_right hu (Real.exp_pos _).le).trans ?_
  refine (div_le_div_of_nonneg_left (by unfold Rule.S; positivity)
    (div_pos hp Rule.positive) (up_le n)).trans ?_
  unfold unit
  rw [div_div_div_cancel_right₀ Rule.positive.ne',div_le_div_iff₀ hp Rule.positive]
  exact he.trans_eq (mul_comm ..)

def dist (n m : ℕ) := (n-m)+(m-n)

theorem dist_sq (n m : ℕ) : ((n:ℝ)/10000-(m:ℝ)/10000)^2 =
    ((dist n m:ℝ)/10000)^2 := by
  unfold dist
  rcases le_total n m with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]
    ring
  rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]
  ring

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end

/-! ### V14RayDensity -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
open Parameters Reference Central Outer Signal Packet Source Estimate
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t : ℝ} {j : Bin} {n r : ℕ} {i : Bool} {p q : Row}

theorem negative_le (c : ℕ) : units (startNeg c) ≤ Real.exp (-((c:ℝ)/2000)^2/50/(2^40)) := by
  let a := Estimate.scale*c^2/(200000000*2^40)+1
  by_cases he : a ≤ Estimate.scale
  · have h : (Estimate.scale:ℝ)*(c:ℝ)^2 < (200000000*2^40:ℝ)*(a:ℝ) := by
      exact_mod_cast Nat.lt_mul_div_succ (Estimate.scale*c^2) (by decide : 0 < 200000000*2^40)
    apply le_trans _ (Real.add_one_le_exp _)
    change (((Estimate.scale-a:ℕ):ℝ)/(Estimate.scale:ℝ)) ≤ _
    rw [div_le_iff₀ scaled_pos,Nat.cast_sub he]
    linarith only [h]
  change (((Estimate.scale-a:ℕ):ℝ)/(Estimate.scale:ℝ)) ≤ _
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge he),Nat.cast_zero,zero_div]
  exact (Real.exp_pos _).le

theorem mass_le (n : ℕ) : units (mass n) ≤ Real.exp (-(center n)^2/50) := by
  refine (raise_le _ _).trans ((pow_le_pow_left₀ (div_nonneg (by positivity) scaled_pos.le)
    (negative_le (98801+2*n)) _).trans ?_)
  rw [←Real.exp_nat_mul]
  unfold Source.center Source.left
  push_cast
  apply Real.exp_le_exp.mpr
  exact le_of_eq (by ring)

theorem density_le (n : ℕ) :
    C / (5*10^42:ℝ) * mass n ≤ 0.001 * dens classical (center n) := by
  have hc : 398942280/10^9 ≤ unitFactor := by
    refine le_trans ?_ Rule.precise_constant.2.1
    norm_num [Rule.C,Rule.S]
  have hw := mul_le_mul hc (mass_le n) (by unfold units; positivity)
    (le_trans (by norm_num) hc)
  unfold units Estimate.scale at hw
  push_cast at hw
  rw [Debit.dens_eq (p:=classical) rfl]
  unfold C
  push_cast
  unfold unitFactor at hw
  linarith only [hw]

theorem price_le (hn : n < 5000) (ha : a ≤ x) (hb : b ≤ c) :
    ((wL n : ℝ) * a + wR n * b) / 1200000000 ≤ price (center n) x c := by
  have h1 := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) (wL n))
  have h2 := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) (wR n))
  have h3 : 4*n ≤ 599802395 := by omega
  unfold Source.price Source.base Source.center Source.left
  unfold wL wR at *
  rw [Nat.cast_sub h3] at h2 ⊢
  push_cast at *
  linarith only [h1,h2]
end Wits.Gaussian.V14.RayProof.Midpoint.Compact
end
end
