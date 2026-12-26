/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterStart
public import WitsBenchmark.V14OuterFamily13

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Local13 Rows.Thirteen
variable {θ x : ℝ}

def nominal (alt : Bool) (θ : ℝ) :=
  if alt then location 12 (argument θ) else -location 1 (argument θ)
def chart (alt : Bool) (θ x : ℝ) := 2*(x-nominal alt θ)/(49.4-nominal alt θ)-1
def edge (alt : Bool) (θ x : ℝ) :=
  if alt then trial (terminal true) (argument θ) (chart true θ x)
  else -trial (terminal false) (argument θ) (-chart false θ x)

theorem zero_tail (x : ℝ) (k n : ℕ) : evaluate x ordinate k (List.replicate n 0) = 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,evaluate,ih];simp [ordinate]

theorem actual_ends (t : ℝ) : location 0 t = -49.4 ∧ location 13 t = 49.4 := by
  change evaluate t ordinate 0 ((-39520000000000000000000:ℤ)::List.replicate 20 0) = -49.4 ∧
    evaluate t ordinate 0 ((39520000000000000000000:ℤ)::List.replicate 20 0) = 49.4
  constructor <;> rw [evaluate,zero_tail,cheb] <;> norm_num [ordinate,scale]

theorem small_argument (hθ : |θ-phase| ≤ 0.003) : |argument θ| ≤ 0.75 := by
  change |(θ-phase)/0.004| ≤ 0.75
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.004),div_le_iff₀ (by norm_num)]
  linarith only [hθ]

theorem nominal_range (alt : Bool) (hθ : |θ-phase| ≤ 0.003) :
    nominal alt θ ∈ Ioo (40.212:ℝ) 40.531 := by
  have hh := last_cuts (small_argument hθ)
  cases alt
  · change -location 1 (argument θ) ∈ _
    constructor <;> linarith only [hh.1.1,hh.1.2]
  exact hh.2

theorem edges (hθ : |θ-phase| ≤ 0.003) (x : ℝ) :
    let f := localPoly cells (argument θ) (fun i => location i (argument θ))
    edge false θ x = -f 0 (-x) ∧ edge true θ x = f 12 x := by
  intro f
  have h₀ := nominal_range false hθ
  change -location 1 (argument θ) ∈ _ at h₀
  have hh : 0 < 49.4 - -location 1 (argument θ) := by linarith only [h₀.2]
  constructor
  · change -trial (cells 0) (argument θ) (-chart false θ x) =
      -trial (cells 0) (argument θ) (2*(-x-location 0 (argument θ))/
        (location 1 (argument θ)-location 0 (argument θ))-1)
    rw [(actual_ends _).1]
    congr 2
    change -(2*(x- -location 1 (argument θ))/(49.4- -location 1 (argument θ))-1) = _
    rw [show location 1 (argument θ)- -49.4 = 49.4- -location 1 (argument θ) by ring]
    apply (mul_left_inj' hh.ne').mp
    rw [neg_mul,sub_mul,sub_mul,div_mul_cancel₀ _ hh.ne',div_mul_cancel₀ _ hh.ne']
    ring
  change trial (cells 12) (argument θ) (chart true θ x) =
    trial (cells 12) (argument θ) (2*(x-location 12 (argument θ))/
      (location 13 (argument θ)-location 12 (argument θ))-1)
  rw [(actual_ends _).2];rfl

theorem starts (alt : Bool) (θ : ℝ) :
    edge alt θ (nominal alt θ) = if alt then start true θ else -start false θ := by
  cases alt <;> simp [edge,chart,start,anchor]

theorem anchor_range (alt : Bool) (hθ : |θ-phase| ≤ 0.003) :
    edge alt θ (nominal alt θ) ∈
      Icc (44.5916-1.39*|θ-phase|) (44.5918+1.39*|θ-phase|) := by
  have hs := abs_le.mp (start_shift alt hθ)
  rw [starts]
  cases alt <;> simp only [Bool.false_eq_true,if_false,if_true] <;> constructor <;>
    linarith only [start_values.1.1,start_values.1.2,start_values.2.1,start_values.2.2,hs.1,hs.2]
end Debit

end Wits.Gaussian.V14.Outer
