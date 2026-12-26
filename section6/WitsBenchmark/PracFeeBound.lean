/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracOrdinate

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

variable {Y : ℕ → ℝ} {i j : ℕ}

theorem fee_bracket (h : Grid Y) (hi : Fits i m n) :
    m*Y i ≤ fee Y i m n ∧ fee Y i m n ≤ m*Y (i+1) := by
  have hh := (slope_safe h hi.1).1
  constructor
  · rw [fee_lower]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hi.2.2.2.1) hh)
  rw [fee_upper]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi.2.2.2.2) hh)

theorem fee_ratio_lo (h : Grid Y) (hi : Fits i m n) :
    n*(Y (i+1)/axis (i+1)) ≤ fee Y i m n := by
  have hh := mul_nonneg (sub_nonneg.mpr hi.2.2.2.2) (slope_safe h hi.1).2
  rw [offset_next] at hh
  rw [← mul_div_assoc,div_le_iff₀ (axis_pos (Nat.succ_pos i)),fee_upper]
  linarith only [hh]

theorem fee_ratio_hi (h : Grid Y) (hi : Fits i m n) (hp : 0 < i) :
    fee Y i m n ≤ n*(Y i/axis i) := by
  have hh := mul_nonneg (sub_nonneg.mpr hi.2.2.2.1) (slope_safe h hi.1).2
  rw [offset] at hh
  rw [← mul_div_assoc,le_div_iff₀ (axis_pos hp),fee_lower]
  linarith only [hh]

theorem fee_monotone (h : Grid Y) (hi : Fits i m n) (hj : Fits j u v)
    (hm : m ≤ u) (hn : n ≤ v) : fee Y i m n ≤ fee Y j u v := by
  rcases lt_trichotomy i j with h1|h1|h1
  · refine (fee_bracket h hi).2.trans (le_trans ?_ (fee_bracket h hj).1)
    exact mul_le_mul hm (h.rising h1 hj.1.le) (h.nonneg _) hj.2.1
  · subst j
    have h2 := slope_safe h hi.1
    exact add_le_add (mul_le_mul_of_nonneg_right hm h2.2) (mul_le_mul_of_nonneg_right hn h2.1)
  have hp := Nat.zero_lt_of_lt h1
  exact (fee_ratio_hi h hi hp).trans ((mul_le_mul hn (h.falling (Nat.succ_pos j) h1 hi.1.le)
    (div_nonneg (h.nonneg _) (axis_pos hp).le) hj.2.2.1).trans (fee_ratio_lo h hj))

def Price (Y : ℕ → ℝ) (i : ℕ) (m n : ℝ) :=
  ⌊fee Y i (max m n) (65536*min m n)/10^8⌋

theorem price_mono (h : Grid Y) (hi : Fits i (max m n) (65536*min m n))
    (hj : Fits j (max u v) (65536*min u v)) (hm : m ≤ u) (hn : n ≤ v) :
    Price Y i m n ≤ Price Y j u v := by
  exact Int.floor_mono (div_le_div_of_nonneg_right (fee_monotone h hi hj
    (max_le_max hm hn) (mul_le_mul_of_nonneg_left (min_le_min hm hn) (by norm_num))) (by norm_num))

end Wits.Gaussian.Local.Route
