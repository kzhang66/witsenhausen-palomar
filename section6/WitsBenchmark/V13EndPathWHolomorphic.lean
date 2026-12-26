/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathWEnvelope
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
variable {y u b c : ℝ} {j : Fin 48}

variable {h : ℝ → ℝ} {z w : ℂ} {R : ℝ}

def primeFactor (force : Bool) (e t : ℂ) :=
  if force then 1+e*t-e^2/2 else 2*e
def primeIntegrand (force : Bool) (h : ℝ → ℝ) (z : ℂ) (y : ℝ) :=
  (primeFactor force (z-h y) (y-z)+integrandFactor force (z-h y) (y-z)*(y-z))*complexPhi (y-z)

theorem prime_identity (force : Bool) (h : ℝ → ℝ) (z : ℂ) (y : ℝ) :
    HasDerivAt (fun a => integrandC force h a y) (primeIntegrand force h z y) z := by
  have he := (hasDerivAt_id' z).sub_const (h y:ℂ)
  have ht := (hasDerivAt_id' z).const_sub (y:ℂ)
  have hp : HasDerivAt (fun a => complexPhi (y-a)) ((y-z)*complexPhi (y-z)) z := by
    unfold complexPhi
    convert (((((ht.pow 2).div_const (2:ℂ)).neg).cexp).const_mul (unitFactor:ℂ)) using 1
    norm_num
    ring
  have hf : HasDerivAt (fun a => integrandFactor force (a-h y) (y-a))
      (primeFactor force (z-h y) (y-z)) z := by
    cases force
    · refine HasDerivAt.congr_deriv (by simpa only [] using! he.fun_pow 2) (Eq.symm ?_)
      simp [primeFactor]
    · refine HasDerivAt.congr_deriv (by simpa only [] using! he.fun_mul ((((he.fun_mul ht).div_const 2).const_add 1))) (Eq.symm ?_)
      simp [primeFactor]
      ring
  refine HasDerivAt.congr_deriv (hf.mul hp) (Eq.symm ?_)
  rw [primeIntegrand]
  ring

def algCap (r s : ℝ) := r*(1+r*s/2)+r^2
def totalCap (r s : ℝ) := algCap r s+(1+r*s+r^2/2+2*r)+algCap r s*s
def circleCap (R y : ℝ) :=
  tail R y*(Real.exp (R^2/2)*totalCap (R+45) (|y|+R))

theorem circleCap_int (R : ℝ) : Integrable (circleCap R) := by
  let a := Growth.con (R+45)
  let b := Growth.id.abs.add (Growth.con R)
  have hc := (a.mul ((Growth.con 1).add ((a.mul b).mul (Growth.con (1/2))))).add a.sq
  have hh := (((Growth.con 1).add (a.mul b)).add (a.sq.mul (Growth.con (1/2)))).add
    ((Growth.con 2).mul a)
  have hp := (Growth.con (Real.exp (R^2/2))).mul ((hc.add hh).add (hc.mul b))
  simpa only [circleCap,totalCap,algCap,div_eq_mul_inv,one_mul] using! tail_times_growth R hp

theorem bound_prime {e t : ℂ} {r s : ℝ} (force : Bool) (he : ‖e‖ ≤ r) (ht : ‖t‖ ≤ s) :
    ‖primeFactor force e t‖ ≤ 1+r*s+r^2/2+2*r := by
  have hr := (norm_nonneg e).trans he
  have hs := (norm_nonneg t).trans ht
  cases force
  · rw [primeFactor,if_neg (by decide),norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
    exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_add_of_nonneg_left (by positivity))
  · rw [primeFactor,if_pos rfl]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (le_refl _)).trans ?_)
    rw [norm_one,norm_mul,norm_div,norm_pow,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
    linarith [mul_le_mul he ht (norm_nonneg _) hr,pow_le_pow_left₀ (norm_nonneg _) he 2]

end Wits.Gaussian.V13.FixedPath
