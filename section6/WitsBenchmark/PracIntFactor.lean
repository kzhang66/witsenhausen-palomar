/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRationalFactor_M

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

set_option maxRecDepth 7000
variable {s N i : ℕ}

theorem bounded_num (hs : 88 ≤ s) (hS : s ≤ 200) (hi : i < N) :
    numerator s N i^2 ≤ fullDen s N := by
  have hp := (cutoff_cap hs hS hi).2
  rw [cutoff_cast (by omega) hi,div_le_iff₀
    (by exact_mod_cast denom_nonzero (show 1 < s by omega) (show 0 < N by omega) :
      (0:ℝ)<divisor s N)] at hp
  have h1 : numerator s N i ≤ 10*divisor s N := by exact_mod_cast hp
  rw [fullDen]
  have h2 := Nat.pow_le_pow_left h1 2
  rw [mul_pow] at h2
  exact h2.trans (Nat.mul_le_mul_right _ (by decide))

theorem exact_factor (hs : 88 ≤ s) (hS : s ≤ 200) (hi : i < N) :
    intFactor s N i = factorG s N i := by
  have hp := denom_nonzero (show 1 < s by omega) (show 0 < N by omega)
  have hd : 0 < fullDen s N := Nat.mul_pos (by decide) (pow_pos hp _)
  have h := Numbers.division (unit*(fullDen s N-numerator s N i^2)) _ hd
  have he : (↑(unit*(fullDen s N-numerator s N i^2)):ℝ)/(fullDen s N:ℝ) =
      unit*rebate (cutoff s N i) := by
    rw [Nat.cast_mul,Nat.cast_sub (bounded_num hs hS hi),rebate,cutoff_cast (by omega) hi]
    have ht : (0:ℝ) < divisor s N := by exact_mod_cast hp
    unfold fullDen
    push_cast
    field_simp
    ring
  rw [he] at h
  symm
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans h.1)).mpr h

def intGrid (s j : ℕ) :=
  pref s * value false s 256 j 4200 (intFactor s 4200) / denominator 4200

theorem value_eq {f h : ℕ → ℕ} {d j : ℕ} {whole : Bool} (hs : ∀ i < N, f i = h i) :
    value whole s d j N f = value whole s d j N h := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [hs _ (Finset.mem_range.mp hi)]

theorem exact_grid (hs : 88 ≤ s) (hS : s ≤ 200) (j : ℕ) :
    intGrid s j = gridInt s j := by
  have he : value false s 256 j 4200 (intFactor s 4200) =
      value false s 256 j 4200 (factorG s 4200) :=
    value_eq (fun _ hi => exact_factor hs hS hi)
  rw [intGrid,gridInt,he]

end Wits.Gaussian.Local.Table
