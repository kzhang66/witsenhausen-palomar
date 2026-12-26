/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterMatrix12
public import WitsBenchmark.V14OuterPhase12

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows.Twelve

def free : Shift → Cut := ![2,3,4,5,7,8,9,10]
def translate (n : Panel) (i : Cell) (v : Shift → ℝ) :=
  ∑ j, (matrix n i j:ℝ)*v j/(2:ℝ)^87
def shift (n : Panel) (c : Cut → ℝ) (x : ℝ) (i : Cell) :=
  translate n i (fun j => c (free j) - Arc.location (free j) x)

theorem displacement {n : Panel} {i : Cell} {v : Shift → ℝ}
    {w : Shift → ℕ} {b : ℕ} (hv : ∀ j, |v j| ≤ (w j:ℝ)/1000)
    (hc : amount w n i < b*2^87) :
    |translate n i v| < (b:ℝ)/1000 := by
  unfold translate
  apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
  refine lt_of_le_of_lt (b:=((amount w n i:ℕ):ℝ)/(1000*2^87)) ?_ ?_
  · rw [amount,Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    rw [abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^87),
      Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]
    have hi := mul_le_mul_of_nonneg_left (hv j) (abs_nonneg (matrix n i j:ℝ))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hi (by positivity : (0:ℝ) ≤ 1000*2^87)]
  · have he : (amount w n i:ℝ) < b*2^87 := by exact_mod_cast hc
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith

theorem nominal_shift {v : Shift → ℝ} (hv : ∀ j, |v j| ≤ (velocity j:ℝ)/1000)
    (n : Panel) (i : Cell) :
    |translate n i v| < if i = 1 ∨ i = 10 then 0.29 else 0.22 := by
  apply lt_of_lt_of_eq (displacement hv (retained n i))
  unfold special;split <;> norm_num

theorem free_cap : ∀ j, radius (free j) = (widened j:ℤ) := by decide +kernel

theorem moved_shift {c : Cut → ℝ} {x : ℝ} (h : Moved c x) (n : Panel) (i : Cell) :
    |shift n c x i| < 0.304 := by
  have hv (j : Shift) : |c (free j) - Arc.location (free j) x| ≤ (widened j:ℝ)/1000 := by
    have hi := h.2.2 (free j)
    rw [coord,free_cap,Int.cast_natCast] at hi
    exact hi
  exact lt_of_lt_of_eq (displacement hv (enlarged n i)) (by norm_num)

end Rows.Twelve

end Wits.Gaussian.V14.Outer
