/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleTaylor

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Local.Numbers

def stage (a : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1,1)
  | j+1 =>
    let pre := stage a j
    let den := pre.2*(S:ℤ)*(↑(43-j:ℕ):ℤ)
    (den+a*pre.1,den)

def ratio (a : ℤ) (j : ℕ) := ((stage a j).1:ℝ)/((stage a j).2:ℝ)

theorem stage_pos (a : ℤ) (hj : j ≤ 43) : 0 < (stage a j).2 := by
  induction j with
  | zero => norm_num [stage]
  | succ j ih =>
    have hs : 0 < S := by norm_num [S]
    have h1 := ih (by omega)
    have h2 : 0 < 43-j := by omega
    simp only [stage]
    positivity

theorem ratio_step (a : ℤ) (hj : n+j=43) (hn : 0<n) :
    ratio a (j+1) = 1 + ratio a j * cents a / (n:ℝ) := by
  have hs := positive
  have hh : 0 < ((stage a j).2:ℝ) := Int.cast_pos.mpr (stage_pos a (by omega))
  simp only [ratio,stage,cents,show 43-j=n by omega]
  push_cast
  field_simp

theorem horner_tail (a : ℤ) (j n : ℕ) (h : n+j=43) :
    partialSum (cents a) 44 = tailValue (cents a) n (ratio a j) := by
  induction j generalizing n with
  | zero =>
    rw [show n=43 by omega,show ratio a 0=1 by norm_num [ratio,stage]]
    unfold tailValue partialSum
    rw [show 44=43+1 by rfl,Finset.sum_range_succ,mul_one]
  | succ j ih =>
    rw [ih (n+1) (by omega), next_value,ratio_step a (n:=n+1) (by omega) (by omega)]

theorem horner_exact (a : ℤ) :
    partialSum (cents a) 44 = ratio a 43 := by
  rw [horner_tail a 43 0 rfl]
  simp [partialSum,tailValue]

end Wits.Gaussian.Reference.Rule
