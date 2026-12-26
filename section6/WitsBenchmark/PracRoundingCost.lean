/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRecursion

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Route
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

theorem carry_baseline (u v : ℝ) :
    (↑(⌊v⌋-⌊u⌋-1):ℝ) ≤ v-u := by
  push_cast
  linarith only [Int.floor_le v,Int.lt_floor_add_one u]

theorem rebalance (p e f : ℤ) (u v : ℝ) :
    (↑(p+e-⌊u⌋-1+⌊v⌋+f):ℝ) ≤ (p:ℝ)+e+(v-u)+f := by
  push_cast
  linarith only [Int.floor_le v,Int.lt_floor_add_one u]

theorem restore (x y c : ℤ) : x+min (y-x) c = min y (x+c) := by omega

theorem append_min (xs : Finset ℕ) (f : ℕ → ℤ) (a : ℤ) (k : ℕ) :
    min (xs.fold min a f) (f k) = (insert k xs).fold min a f := by
  by_cases hk : k ∈ xs
  · rw [Finset.insert_eq_of_mem hk]
    apply min_eq_left
    induction xs using Finset.induction_on with
    | empty => simp at hk
    | @insert x s hx ih =>
      rw [Finset.fold_insert hx]
      rcases Finset.mem_insert.mp hk with he|he
      · rw [he];exact min_le_left _ _
      exact (min_le_right _ _).trans (ih he)
  rw [Finset.fold_insert hk,min_comm]

def unitG (d : ℕ) := (3842500*d^2*625-400*d^2*d^2)/(625*625)
def pay (x c : ℕ) := x*c/10^8

theorem unit_g {d : ℕ} (hd : d ≤ 200) :
    (unitG d:ℝ)/10^8 ≤ 0.038425*(0.04*d)^2-0.000004*(0.04*d)^4 ∧
    0.038425*(0.04*d)^2-0.000004*(0.04*d)^4 < ((unitG d:ℝ)+1)/10^8 := by
  have hn : 400*d^2*d^2 ≤ 3842500*d^2*625 := by
    have hh := Nat.mul_le_mul_left (400*d^2) (Nat.pow_le_pow_left hd 2)
    exact hh.trans (by linarith [Nat.zero_le (d^2)])
  have hv := Numbers.division (3842500*d^2*625-400*d^2*d^2) (625*625) (by decide)
  let u := unitG d
  change (u:ℝ) ≤ _ ∧ _ < (u:ℝ)+1 at hv
  rw [Nat.cast_sub hn] at hv
  push_cast at hv
  exact ⟨by unfold u at hv;linarith only [hv.1],by unfold u at hv;linarith only [hv.2]⟩

theorem pay_bound (x c : ℕ) :
    (pay x c:ℝ)/10^11 ≤ (x:ℝ)/10^11*(c/10^8) := by
  have hh := (Numbers.division (x*c) (10^8) (by decide)).1
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hh
  exact (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 10^11)).trans (le_of_eq (by ring))

theorem vertex_pay (x : ℕ) {d : ℕ} (hd : d ≤ 200) :
    (pay x (unitG d):ℝ)/10^11 ≤
      (x:ℝ)/10^11*(0.038425*(0.04*d)^2-0.000004*(0.04*d)^4) :=
  (pay_bound _ _).trans (mul_le_mul_of_nonneg_left (unit_g hd).1 (by positivity))

end Wits.Gaussian.Local.Route
