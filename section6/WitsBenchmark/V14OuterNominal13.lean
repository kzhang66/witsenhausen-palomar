/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathSquare_M
public import WitsBenchmark.V14OuterMatrix12

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Lift

def retained : Fin 11 → ℕ := ![450,350,160,100,80,65,80,100,160,350,450]
def amount (w : Fin 11 → ℕ) (i : Fin 13) : ℕ := ∑ j, (matrix i j).natAbs * w j
theorem sum_check : ∀ i, amount retained i < 280*2^105 := by decide +kernel
theorem norm_check : ∀ i, 10 * amount (fun _ => 1) i < 11*2^105 := by decide +kernel

theorem nominal_shift {v : Fin 11 → ℝ} (hv : ∀ j, |v j| ≤ (retained j:ℝ)/1000) (i : Fin 13) :
    |shift v i| < 0.28 := by
  unfold shift
  apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
  refine lt_of_le_of_lt (b:=((amount retained i:ℕ):ℝ)/(1000*2^105)) ?_ ?_
  · rw [amount,Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    rw [abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^105),
      Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]
    have hi := mul_le_mul_of_nonneg_left (hv j) (abs_nonneg (matrix i j:ℝ))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hi (by positivity : (0:ℝ) ≤ 1000*2^105)]
  · have he : (amount retained i:ℝ) < 280*2^105 := by exact_mod_cast sum_check i
    rw [div_lt_iff₀ (by positivity)]
    linarith

theorem norm13 (i : Fin 13) : (∑ j, |(matrix i j:ℝ)/(2:ℝ)^105|) < 1.10 := by
  have he : 10 * (amount (fun _ => 1) i:ℝ) < 11*2^105 := by exact_mod_cast norm_check i
  simp only [abs_div,abs_of_pos (by positivity : (0:ℝ)<2^105),←Finset.sum_div]
  simp only [amount,mul_one,Nat.cast_sum,Nat.cast_natAbs,Int.cast_abs] at he
  rw [div_lt_iff₀ (by positivity)]
  linarith

end Lift

namespace Rows.Twelve
theorem norm12 (n : Panel) (i : Cell) :
    (∑ j, |(matrix n i j:ℝ)/(2:ℝ)^87|) < 1.10 := by
  have he : 10 * (amount (fun _ => 1) n i:ℝ) < 11*2^87 := by exact_mod_cast row_norm n i
  simp only [abs_div,abs_of_pos (by positivity : (0:ℝ)<2^87),←Finset.sum_div]
  simp only [amount,mul_one,Nat.cast_sum,Nat.cast_natAbs,Int.cast_abs] at he
  rw [div_lt_iff₀ (by positivity)]
  linarith
end Rows.Twelve

end Wits.Gaussian.V14.Outer
