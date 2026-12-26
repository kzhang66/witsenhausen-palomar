/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterRational

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

namespace Calc
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def pt (n : ℕ) := (n:ℝ)/1000
variable {i j : ℕ}

theorem coeff_pos (hi : 0 < i) (j : ℕ) :
    0 < (coeff i j).1 ∧ 0 < (coeff i (j+1)).2 := by
  change 0 < (Saving.Hard.Price.coef (2*i) j).1 ∧ 0 < (Saving.Hard.Price.coef (2*i) (j+1)).2
  induction j with
  | zero => exact ⟨Nat.zero_lt_one,show 0 < 2000 from by decide⟩
  | succ j ih =>
    rw [coef_step]
    refine ⟨?_,Nat.add_pos_left (Nat.mul_pos (by omega) ih.2) _⟩
    cases j with
    | zero => exact show 0 < 2*i from by omega
    | succ j =>
      rw [coef_step]
      exact Nat.add_pos_left (Nat.mul_pos (by omega) ih.1) _

def rate (p : Parameters) (r : ℝ) := 25*dens p r / tail p r

def mass (p : Parameters) (r : ℝ) := tail p r / dens p r

theorem density_pos (p : Parameters) (r : ℝ) : 0 < dens p r := by
  apply gaussianPDFReal_pos
  exact p.Vpos

theorem positive_rate (p : Parameters) (r : ℝ) : 0 < rate p r :=
  div_pos (mul_pos (by norm_num) (density_pos p r)) (tpos p r)

theorem positive_mass (p : Parameters) (r : ℝ) : 0 < mass p r :=
  div_pos (tpos p r) (density_pos p r)

theorem coeff_at (p : Parameters) (i j : ℕ) :
    (-2000:ℝ)^j*integralMoment p j (pt i) =
    ((coeff i j).1:ℝ)*tail p (pt i) - 25*((coeff i j).2:ℝ)*dens p (pt i) :=
  coef_identity p (2*i) j (by simp only [pt,Nat.cast_mul,Nat.cast_ofNat];ring)

theorem bound_odd (hp : p.σ=5) (i : ℕ) :
    ((coeff i 71).1:ℝ)*tail p (pt i) ≤ 25*((coeff i 71).2:ℝ)*dens p (pt i) := by
  apply sub_nonpos.mp
  rw [←coeff_at]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (positive_moment hp ..)

theorem low_rate (hp : p.σ=5) (hi : 0 < i) :
    (loH i).val ≤ rate p (pt i) := by
  rw [loH,val_frac _ (coeff_pos hi 70).2,rate,div_le_div_iff₀
    (by exact_mod_cast (coeff_pos hi 70).2) (tpos p _)]
  linarith only [bound_odd hp i]

theorem high_mass (hp : p.σ=5) (hi : 0 < i) :
    mass p (pt i) ≤ (hiM i).val := by
  rw [hiM,val_frac _ (coeff_pos hi 71).1,mass,div_le_div_iff₀
    (density_pos p _) (by exact_mod_cast (coeff_pos hi 71).1),Nat.cast_mul,Nat.cast_ofNat]
  linarith only [bound_odd hp i]

theorem high_rate (hp : p.σ=5) (hi : 0 < i) :
    rate p (pt i) ≤ (hiH i).val := by
  rw [hiH,val_frac _ (coeff_pos hi 69).2,rate,div_le_div_iff₀
    (tpos p _) (by exact_mod_cast (coeff_pos hi 69).2)]
  have hh := mul_nonneg (by norm_num : (0:ℝ) ≤ (-2000)^70)
    (positive_moment hp 70 (pt i))
  rw [coeff_at] at hh
  linarith only [hh]

end Calc

end Wits.Gaussian.V14.Geo.OuterTrial
