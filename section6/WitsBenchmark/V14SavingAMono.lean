/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingACoeff
public import WitsBenchmark.V14SavingTrig
public import WitsBenchmark.V14SavingKnot

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price
namespace Acc

def poly (x : ℝ) (m n : ℕ) :=
  ∑ i ∈ Finset.range n, (-1:ℝ)^i * (x^2)^i/(2*i+m).factorial

theorem fact_eq (i : ℕ) : fac i = i.factorial := by
  induction i with
  | zero => rfl
  | succ i hi => rw [fac,hi,Nat.factorial_succ]

theorem ratio_coeff (j m i : ℕ) :
    (pnum j i:ℝ)/(pden m i:ℝ) =
    10^19*((freq*step j)^2)^i/(2*i+m).factorial := by
  unfold pnum pden step
  rw [fact_eq,mul_pow freq,freq_sq]
  push_cast
  rw [show (2:ℝ)/0.765*((j:ℝ)/100)^2 = j*j/(3825:ℝ) by ring,div_pow]
  ring

theorem div_err {a b : ℕ} (hb : 0 < b) :
    |((a/b:ℕ):ℝ)-(a:ℝ)/b| ≤ 1 := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have h₁ : ((a/b:ℕ):ℝ) * b ≤ a := by exact_mod_cast Nat.div_mul_le_self a b
  have h₂ : (a:ℝ) < (((a/b:ℕ):ℝ)+1) * b := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  rw [abs_le]
  constructor
  · linarith only [(div_lt_iff₀ hb').mpr h₂]
  linarith only [(le_div_iff₀ hb').mpr h₁]

theorem part_err (j m i : ℕ) :
    |(part j m i:ℝ)-10^19*((-1:ℝ)^i * ((freq*step j)^2)^i/(2*i+m).factorial)| ≤ 1 := by
  have hh := div_err (a:=pnum j i) (b:=pden m i) (by
    unfold pden
    rw [fact_eq]
    exact Nat.mul_pos (by positivity) (Nat.factorial_pos _))
  rw [ratio_coeff] at hh
  rw [show (10:ℝ)^19*((-1:ℝ)^i*((freq*step j)^2)^i/(2*i+m).factorial)=
    (-1:ℝ)^i*(10^19*((freq*step j)^2)^i/(2*i+m).factorial) by ring,part]
  push_cast
  rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact hh

theorem wave_err (j m n : ℕ) :
    |(wave j m n:ℝ)-10^19*poly (freq*step j) m n| ≤ (n:ℝ) := by
  induction n with
  | zero => simp [wave,poly]
  | succ n ih =>
    rw [wave,poly,Finset.sum_range_succ,Int.cast_add,mul_add,add_sub_add_comm,Nat.cast_succ]
    exact (abs_add_le _ _).trans (add_le_add ih (part_err j m n))

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
