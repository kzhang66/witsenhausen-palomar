/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleDropped

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {ι : Type} [Fintype ι] {m u : ι → ℝ} {z : ℂ}
variable {w v : ι → ℝ}
variable {W M U X : ι → ℤ} {T : ℤ → ι → ℤ}

def imom (W U : ι → ℤ) (k : ℕ) : ℤ := ∑ i, W i*(U i)^k
def roundedCol (W U : ι → ℤ) : ℤ := imom W U 2 - (imom W U 1)^2 / imom W U 0

theorem decode_moment (W U : ι → ℤ) (k : ℕ) :
    mom (decode W) (decode U) k = (imom W U k:ℝ)/((S:ℝ)*S^k) := by
  rw [mom,imom,Int.cast_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [decode,cents,div_pow,Int.cast_mul,Int.cast_pow,div_mul_div_comm]

theorem decode_price (W U : ι → ℤ) :
    fitCost (decode W) (decode U) =
      ((imom W U 2:ℝ)-(imom W U 1:ℝ)^2/(imom W U 0:ℝ))/(S:ℝ)^3 := by
  rw [fitCost,decode_moment,decode_moment,decode_moment,pow_zero,pow_one,mul_one]
  have hs := positive
  by_cases ha : (imom W U 0:ℝ)=0
  · rw [ha,zero_div,div_zero,div_zero]
    ring
  field_simp

theorem int_rounded {a d : ℤ} (hd : 0 ≤ d) :
    0 ≤ (a:ℝ)^2/(d:ℝ)-((a^2/d:ℤ):ℝ) ∧ (a:ℝ)^2/(d:ℝ)-((a^2/d:ℤ):ℝ) < 1 := by
  rcases hd.eq_or_lt with h|h
  · rw [← h];norm_num
  have he : ⌊(a:ℝ)^2/(d:ℝ)⌋ = a^2/d := by
    rw [← Int.cast_pow,floor_divided h]
  rw [← he]
  exact ⟨sub_nonneg.mpr (Int.floor_le _),by linarith only [Int.lt_floor_add_one ((a:ℝ)^2/(d:ℝ))]⟩

theorem decode_nonneg (a : ℤ) : 0 ≤ cents a ↔ 0 ≤ a := by
  rw [cents,le_div_iff₀ positive,zero_mul,Int.cast_nonneg_iff]

theorem column_floor (hw : ∀ i, 0 ≤ decode W i) (U : ι → ℤ) :
    0 ≤ (roundedCol W U:ℝ)/(S:ℝ)^3 - fitCost (decode W) (decode U) ∧
    (roundedCol W U:ℝ)/(S:ℝ)^3 - fitCost (decode W) (decode U) ≤ 1/(S:ℝ)^3 := by
  have hh : 0 ≤ imom W U 0 := by
    simp only [imom,pow_zero,mul_one]
    exact Finset.sum_nonneg fun i _ => (decode_nonneg _).mp (hw i)
  have he := int_rounded (a:=imom W U 1) hh
  rw [roundedCol,decode_price,Int.cast_sub,← sub_div,sub_sub_sub_cancel_left]
  exact ⟨div_nonneg he.1 (pow_nonneg positive.le _),
    div_le_div_of_nonneg_right he.2.le (pow_nonneg positive.le _)⟩

end Wits.Gaussian.Reference.Rule
