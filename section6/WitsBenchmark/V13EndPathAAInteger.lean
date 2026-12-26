/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAASample_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

def tally430 (q : Bool) (θ u : ℝ) (k : ℤ) : ℤ :=
  let e := sf430 u-fit430 θ k
  let z := k*d430-sf430 u*135
  let a := mesh430 (sf430 u) k
  if q then a*e*(2*135*(d430:ℤ)^2+e*z) else a*e*e

def divisor430 (q : Bool) : ℤ :=
  if q then 2*135^2*(d430:ℤ)^3 else 135*(d430:ℤ)^2
def noise430 (q : Bool) (θ u : ℝ) :=
  (∑ k ∈ retained135, tally430 q θ u k)/divisor430 q
def effort430 (q : Bool) (x u : ℝ) :=
  if q then (sf430 u-sf430 x)/25 else (sf430 u-sf430 x)^2/(25*(d430:ℤ))
def row430 (q : Bool) (θ x u : ℝ) := effort430 q x u + noise430 q θ u

theorem divisor_pos (q : Bool) : 0 < divisor430 q := by
  cases q <;> norm_num [divisor430,d430]

theorem tally_exact (q : Bool) (θ u : ℝ) (k : ℤ) :
    (tally430 q θ u k:ℝ)/(divisor430 q:ℝ) = meshAtom q θ u k / 135 * d430 := by
  have hp := d430_pos
  cases q <;> simp only [tally430,divisor430,meshAtom,rowAtom,grid135,val430,
    Bool.false_eq_true,if_false,if_true] <;> push_cast <;> field_simp <;> ring

theorem noise_exact (q : Bool) (θ u : ℝ) :
    noise430 q θ u = sf430 ((∑ k ∈ retained135, meshAtom q θ u k)/135) := by
  rw [noise430,←floor_divided (divisor_pos q),sf430,Int.cast_sum,Finset.sum_div,
    Finset.sum_div,Finset.sum_mul]
  simp only [tally_exact]

theorem effort_exact (q : Bool) (x u : ℝ) :
    effort430 q x u = sf430
      (0.04*(if q then val430 (sf430 u)-val430 (sf430 x)
        else (val430 (sf430 u)-val430 (sf430 x))^2)) := by
  have hp := d430_pos
  cases q
  · simp only [effort430,sf430,val430,Bool.false_eq_true,if_false]
    rw [←floor_divided (by norm_num [d430] : (0:ℤ)<25*d430)]
    congr 1
    push_cast
    field_simp
    ring
  simp only [effort430,sf430,val430,if_true]
  rw [←floor_divided (by norm_num : (0:ℤ)<25)]
  congr 1
  push_cast
  field_simp
  ring

end Wits.Gaussian.V13.FixedPath
