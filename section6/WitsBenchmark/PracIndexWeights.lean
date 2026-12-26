/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracMixTable
public import WitsBenchmark.PracSourceFloor_T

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

set_option maxRecDepth 6000
variable {s N i j : ℕ}
def gap (s : ℕ) := (s:ℝ)/25
def hundred (s N i : ℕ) :=
  if 280*N ≤ 4*(s-1)*i then 100 else
  if 260*N ≤ 4*(s-1)*i then 95 else
  if 240*N ≤ 4*(s-1)*i then 76 else
  if 225*N ≤ 4*(s-1)*i then 52 else
  if 200*N ≤ 4*(s-1)*i then 27 else 10
def massW (s N i : ℕ) := (hundred s N i:ℝ)/100
def node (s N i : ℕ) := expUpper (s*s*i*i) (1250*N*N)

theorem gap_pos (hs : 0 < s) : 0 < gap s := by rw [gap];positivity

theorem hundred_pos (s N i : ℕ) : 0 < hundred s N i := by
  unfold hundred;split_ifs <;> decide

theorem massW_pos (s N i : ℕ) : 0 < massW s N i := by
  have hh := hundred_pos s N i
  unfold massW;positivity

theorem step_down (hs : 1 ≤ s) : gap (s-1) = gap s-0.04 := by
  rw [gap,gap,Nat.cast_sub hs,Nat.cast_one];ring

theorem step_up (s : ℕ) : gap (s+1) = gap s+0.04 := by
  rw [gap,gap,Nat.cast_add,Nat.cast_one];ring

theorem weight_exact (s i : ℕ) (hN : 0 < N) :
    massW s N i = ladder (gap (s-1)*point N i) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  let z := gap (s-1)*point N i
  have hz : 0 ≤ z := by unfold z gap point;positivity
  have hcut (a : ℕ) : a*N ≤ 4*(s-1)*i ↔ ¬z < (a:ℝ)/100 := by
    rw [not_lt]
    have h1 : (a:ℝ)*N ≤ 4*↑(s-1:ℕ)*i ↔ a*N ≤ 4*(s-1)*i := by norm_cast
    rw [← h1]
    unfold z gap point
    rw [← mul_div_assoc,le_div_iff₀ hn]
    constructor <;> intro h <;> linarith
  change _ = ladder z
  rw [ladder,abs_of_nonneg hz,massW,hundred]
  simp only [hcut]
  push_cast
  split_ifs <;> norm_num <;> linarith

theorem node_lower (hs : s ≤ 200) (hN : 0 < N) (hi : i ≤ N) :
    exp ((gap s)^2*(point N i)^2/2) ≤ amount (node s N i) := by
  have hu := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hs hs) hi) hi
  have h1 : s*s*i*i ≤ 32*(1250*N*N) := hu.trans (by exact le_of_eq (by ring))
  have h2 := exp_upper _ _ (by positivity : 0 < 1250*N*N) h1
  refine le_trans (le_of_eq ?_) h2
  congr 1
  rw [gap,point];push_cast;ring

end Wits.Gaussian.Local.Table
