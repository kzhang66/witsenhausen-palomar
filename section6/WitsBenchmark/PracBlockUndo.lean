/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBlockReceipt
public import WitsBenchmark.PracRuleFloor

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1600
variable {a b c d e i j k m n p q r t u v w x y z : ℕ} {dir : Bool}

variable {ι : Type} [Fintype ι] {W U : ι → ℤ} {f s : ℕ}

def shifted (W U : ι → ℤ) (k : ℕ) := ∑ i, W i * (U i+offset)^k

theorem unshift_zero (W U : ι → ℤ) : shifted W U 0 = imom W U 0 := by
  simp only [shifted,imom,pow_zero]

theorem unshift_first (W U : ι → ℤ) :
    shifted W U 1 - offset * shifted W U 0 = imom W U 1 := by
  rw [shifted,shifted,Finset.mul_sum,← Finset.sum_sub_distrib,imom]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem unshift_second (W U : ι → ℤ) :
    shifted W U 2 + offset*(offset*shifted W U 0) - 2*offset*shifted W U 1 =
      imom W U 2 := by
  simp only [shifted,imom,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sec_eq (hd : (d:ℤ) = shifted W U 0) (hf : (f:ℤ) = shifted W U 1)
    (hs : (s:ℤ) = shifted W U 2) (hw : ∀ i, 0 ≤ W i) :
    (sec d f s:ℤ) = imom W U 2 := by
  have he := unshift_second W U
  rw [← hd,← hf,← hs] at he
  have hp : 0 ≤ imom W U 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hl : 2*offset*f ≤ s+offset*(offset*d) := by
    rw [← he,sub_nonneg] at hp
    exact_mod_cast hp
  rw [sec,Int.natCast_sub hl]
  push_cast
  exact he

theorem square_mag (f z : ℕ) :
    (((f-z)+(z-f):ℕ):ℤ)*(((f-z)+(z-f):ℕ):ℤ) = ((f:ℤ)-z)^2 := by
  rcases le_total z f with h|h
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Int.natCast_sub h,pow_two]
  rw [Nat.sub_eq_zero_of_le h,zero_add,Int.natCast_sub h]
  ring

theorem project_eq (hd : (d:ℤ) = shifted W U 0) (hf : (f:ℤ) = shifted W U 1) :
    (project d f:ℤ) = imom W U 1 ^ 2 / imom W U 0 := by
  unfold project
  dsimp only
  rw [Int.natCast_ediv,Nat.cast_mul,square_mag,Nat.cast_mul,hf,hd,unshift_first,unshift_zero]

end Wits.Gaussian.Reference.Rule.Block
