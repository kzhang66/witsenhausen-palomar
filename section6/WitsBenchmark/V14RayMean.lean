/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayCalibration_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}

theorem scaled (a : ℝ) (b : ℝ) {p q : ℕ} (ha : 0 ≤ a) (hb : 0 < b)
    (h₁ : unit p ≤ 10^36*a) (h₂ : 10^36*b ≤ unit q) :
    (p:ℝ)/((p:ℝ)+q) ≤ a/(a+b) := by
  have hp := Nat.cast_nonneg (α:=ℝ) p
  have hq : 0 < (q:ℝ) := by
    have hx : 0 < unit q := lt_of_lt_of_le (by positivity) h₂
    rwa [unit,lt_div_iff₀ Rule.positive,zero_mul] at hx
  have h₃ := mul_le_mul_of_nonneg_right h₁ hb.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ ha
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₅ : unit p * b ≤ a * unit q := by linarith only [h₃,h₄]
  unfold unit at h₅
  rw [div_mul_eq_mul_div,←mul_div_assoc] at h₅
  have h₆ := (div_le_div_iff_of_pos_right Rule.positive).mp h₅
  linarith only [h₆]

theorem lower_quotient (t p q : ℕ) (hq : 0 < (q:ℝ)) :
    ((t*p/(p+q):ℕ):ℝ) ≤ (t:ℝ) * ((p:ℝ)/((p:ℝ)+q)) := by
  have h := div_lower (t*p) (p+q)
  rw [Nat.cast_mul,Nat.cast_add] at h
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  exact h

theorem early_mean (i : Bool) (k : ℕ) :
    (↑((meanH i-359600)*10000*(10^13*nearBase k)/(10^13*nearBase k+upperM i k):ℕ):ℝ) ≤
      10^8 * (((rates i).H-35.96) * nearDensity (coord k) /
        (nearDensity (coord k)+farUpper (rates i) (coord k))) := by
  have ha := near_pos (coord k)
  have hb : 0 < farUpper (rates i) (coord k) :=
    mul_pos (mul_pos (rates_ok i).2.2.1 (rates_ok i).2.1) (phi_pos ..)
  have h₁ : unit (10^13*nearBase k) ≤ 10^36*nearDensity (coord k) := by
    rw [u_mul]
    push_cast
    linarith only [near_le k]
  have h₂ := upperM_le i k
  have hq : 0 < (upperM i k:ℝ) := by
    have hx : 0 < unit (upperM i k) := lt_of_lt_of_le (by positivity) h₂
    rwa [unit,lt_div_iff₀ Rule.positive,zero_mul] at hx
  refine (lower_quotient ((meanH i-359600)*10000) (10^13*nearBase k) _ hq).trans (le_trans (mul_le_mul_of_nonneg_left
    (scaled _ _ ha hb h₁ h₂) (Nat.cast_nonneg (α:=ℝ) ((meanH i-359600)*10000))) ?_)
  rw [show (↑((meanH i-359600)*10000:ℕ):ℝ) = 10^8*((rates i).H-35.96) by
    cases i <;> norm_num [meanH,rates]]
  exact le_of_eq (by ring)

theorem less_cut (k : ℕ) : coord k < 44.59 ↔ k < 445900 := by
  rw [coord,div_lt_iff₀ (by norm_num : (0:ℝ) < 10000)]
  norm_num

theorem le_cut (k : ℕ) : coord k ≤ 47 ↔ k ≤ 470000 := by
  rw [coord,div_le_iff₀ (by norm_num : (0:ℝ) < 10000)]
  norm_num

theorem mean_bound (i : Bool) (k : ℕ) :
    upperMean (rates i) (coord k) ≤ (meanCode i k:ℝ)/10^8 := by
  have ht : 10^8 * (rates i).H = (↑(meanH i*10000:ℕ):ℝ) := by
    cases i <;> norm_num [rates,meanH]
  have hg : 10^8 * (rates i).G = (↑(meanG i*10000:ℕ):ℝ) := by
    cases i <;> norm_num [rates,meanG]
  simp only [upperMean,meanCode,less_cut,le_cut]
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<10^8)]
  split_ifs with h₀ h₁
  ·
    have h₃ := early_mean i k
    have h₄ (a b : ℕ) : (a:ℝ)-(b:ℝ) ≤ ↑(a-b:ℕ) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show a ≤ a-b+b by omega)
    refine le_trans ?_ (h₄ _ _)
    linarith only [ht,h₃]
  · linarith only [ht]
  linarith only [hg]
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
