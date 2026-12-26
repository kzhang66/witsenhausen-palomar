/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapMills
public import Wits.Certificates

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
def unit : ℕ := 10^15
def val (x : ℕ) := (x:ℝ)/(unit:ℝ)
def tick (j : ℕ) := (j:ℝ)/100
def raw (x : ℕ) := unit * (20000*2^18 - x) / (20000*2^18)
def step (a : ℕ) := a*a / unit
def recur (a : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => step (recur a n)
def ar (x : ℕ) := recur (raw x) 18
def part (b G j : ℕ) : ℕ := b * G * ar (G * (G-2*j))
def trace (g G b j : ℕ) : ℕ :=
  let q := part b G j
  g*q*unit / (100*(g*unit+q))
def atom (g G b j : ℕ) : ℕ :=
  let a := trace g G b j
  if 100*unit ≤ j*a then
    3989 * ar ((j+1)^2) * a * a / (1000000 * unit^2) else 0
def total (g G b : ℕ) := ∑ i ∈ Finset.range 245, atom g G b (180+i)

theorem unit_pos : 0 < (unit:ℝ) := by norm_num [unit]
theorem val_nonneg (a : ℕ) : 0 ≤ val a := by unfold val;positivity
theorem tick_nonneg (a : ℕ) : 0 ≤ tick a := by unfold tick;positivity

theorem lower_div (x y : ℕ) : ((x/y:ℕ):ℝ)*y ≤ x := by
  exact_mod_cast Nat.div_mul_le_self x y

theorem step_le (a : ℕ) : val (step a) ≤ (val a)^2 := by
  have hu := unit_pos
  have hh := lower_div (a*a) unit
  rw [Nat.cast_mul] at hh
  unfold val step
  rw [div_pow,pow_two (unit:ℝ),←div_div,div_le_div_iff_of_pos_right hu,le_div_iff₀ hu,pow_two]
  exact hh

theorem recur_bound (a n : ℕ) : val (recur a n) ≤ (val a)^(2^n) := by
  induction n with
  | zero => simp [recur]
  | succ n ih =>
    rw [recur,pow_succ,pow_mul]
    exact (step_le _).trans (pow_le_pow_left₀ (val_nonneg _) ih 2)

theorem raw_bound (x : ℕ) : val (raw x) ≤ Real.exp (-((x:ℝ)/20000)/2^18) := by
  by_cases h : x ≤ 20000*2^18
  · refine le_trans ?_ (Real.add_one_le_exp _)
    have hh := lower_div (unit * (20000*2^18-x)) (20000*2^18)
    have hu := unit_pos
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h] at hh
    unfold val raw
    rw [div_le_iff₀ hu]
    push_cast at hh
    linarith only [hh]
  · simp only [raw,Nat.sub_eq_zero_of_le (lt_of_not_ge h).le,mul_zero,Nat.zero_div,val,
      Nat.cast_zero,zero_div]
    exact (Real.exp_pos _).le

theorem ar_bound (x : ℕ) : val (ar x) ≤ Real.exp (-((x:ℝ)/20000)) := by
  apply (recur_bound (raw x) 18).trans
  apply (pow_le_pow_left₀ (val_nonneg _) (raw_bound x) (2^18:ℕ)).trans
  rw [←Real.exp_nat_mul]
  push_cast
  exact le_of_eq (by congr 1;ring)

end Gap

end Wits.Gaussian.V14.Outer
