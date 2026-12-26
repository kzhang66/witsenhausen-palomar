/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracLiftInteger
public import WitsBenchmark.PracMultiplier
public import WitsBenchmark.PracEncoding

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Sites
variable {n t u A B : ℕ}

def delta (n t u : ℕ) :=
  if n=0 then 0 else if t ≤ n then 480*(n*u-t^2)/(n*10^8)
    else 480*(u+n-2*t)/10^8

theorem cast_div (A : ℕ) (h : 0 < B) :
    ((A/B:ℕ):ℤ) = ⌊(A:ℝ)/B⌋ := by
  symm
  rw [Int.floor_eq_iff,Int.cast_natCast]
  exact Numbers.division A B h

theorem inside_mass (hn : 0 < n) (ht : t ≤ n) (h0 : 0 ≤ minimumQ n t u) :
    t^2 ≤ n * u := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [minimumQ,if_pos hp,abs_of_nonneg (Nat.cast_nonneg _),if_pos
    (show (t:ℝ) ≤ n by exact_mod_cast ht),sub_nonneg,div_le_iff₀ hp,mul_comm] at h0
  exact_mod_cast h0

theorem outside_mass (hn : 0 < n) (ht : n < t) (h0 : 0 ≤ minimumQ n t u) :
    2*t ≤ u+n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [minimumQ,if_pos hp,abs_of_nonneg (Nat.cast_nonneg _),if_neg
    (not_le.mpr (show (n:ℝ) < t by exact_mod_cast ht))] at h0
  have hh : 2*(t:ℝ) ≤ u+n := by linarith only [h0]
  exact_mod_cast hh

theorem delta_formula (h0 : 0 ≤ minimumQ n t u) :
    (delta n t u:ℤ) = ⌊480/(10:ℝ)^8*minimumQ n t u⌋ := by
  rcases Nat.eq_zero_or_pos n with hn|hn
  · subst n;simp [delta,minimumQ]
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [delta,if_neg hn.ne',minimumQ,if_pos hp,abs_of_nonneg (Nat.cast_nonneg _)]
  rcases le_or_gt t n with ht|ht
  · rw [if_pos ht,if_pos (show (t:ℝ) ≤ n by exact_mod_cast ht),cast_div _ (by positivity),
      Nat.cast_mul,Nat.cast_sub (inside_mass hn ht h0)]
    push_cast
    congr 1
    field_simp;ring
  rw [if_neg (not_le.mpr ht),if_neg (not_le.mpr (show (n:ℝ) < t by exact_mod_cast ht)),
    cast_div _ (by norm_num),Nat.cast_mul,Nat.cast_sub (outside_mass hn ht h0)]
  push_cast
  congr 1
  ring

end Wits.Gaussian.Local.Table
