/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracDInteger

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Numbers
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

theorem division (m d : ℕ) (hd : 0 < d) :
    ((m/d:ℕ):ℝ) ≤ (m:ℝ)/d ∧ (m:ℝ)/d < ((m/d:ℕ):ℝ)+1 := by
  have h1 : (0:ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ h1,div_lt_iff₀ h1]
  have hh : m < (m/d+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_add_one _)
  exact ⟨by exact_mod_cast Nat.div_mul_le_self m d,by exact_mod_cast hh⟩

theorem exact_floor {r : ℕ} (hr : r ≤ 35) (j : ℕ) :
    (profileInt r j:ℝ)/10^8 ≤ profileD (r/100) (j/25) ∧
      profileD (r/100) (j/25) < ((profileInt r j:ℝ)+1)/10^8 := by
  have hh : 0 < normalD r := by
    have hv := base_pos r
    unfold normalD divisorD;positivity
  have hd := division (10^8*rawD r j) _ hh
  rw [integerD hr,div_le_iff₀ (by norm_num : (0:ℝ) < 10^8),lt_div_iff₀ (by norm_num : (0:ℝ) < 10^8)]
  have he : ((10^8*rawD r j:ℕ):ℝ)/(normalD r:ℝ) =
      (rawD r j:ℝ)/normalD r * 10^8 := by push_cast;ring
  rw [he] at hd
  exact hd

theorem exact_site {r : ℕ} (hr : r ≤ 35) (i j : ℤ) :
    (profileInt r (j-i).natAbs:ℝ)/10^8 ≤ profileD (r/100) |site j-site i| := by
  have he : |site j-site i| = (↑(j-i).natAbs:ℝ)/25 := by
    rw [site,site,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.04),
      Nat.cast_natAbs,Int.cast_abs,Int.cast_sub]
    ring
  rw [he]
  exact (exact_floor hr _).1

end Wits.Gaussian.Local.Numbers
