/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathYCentre_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


theorem lam_floor (k : Fin 11) : 3/10^16 < lam k^2 := by
  have he : 3*(lambdaUnit:ℝ)^2 < 10^16*(lambdaN k:ℝ)^2 := by exact_mod_cast (check_weights k).1
  rw [lam,div_pow,div_lt_div_iff₀ (by norm_num) (by norm_num [lambdaUnit])]
  linarith only [he]

theorem lam_pos (k : Fin 11) : 0 < lam k := by
  have hh : 0 ≤ lam k := by unfold lam; positivity
  nlinarith [lam_floor k]

theorem lam_center (k : Fin 11) :
    (1-1/10^14)*lam k^2 ≤ sourcePdf (cutRef (freeIndex k)) ∧
      sourcePdf (cutRef (freeIndex k)) ≤ (1+1/10^14)*lam k^2 := by
  have hl : (((tightBase-1:ℕ):ℝ))*massBot*(lambdaN k:ℝ)^2 ≤
      (tightBase:ℝ)*centralMin k*(lambdaUnit:ℝ)^2 := by exact_mod_cast (check_weights k).2.2.1
  have hu : (tightBase:ℝ)*centralMax k*(lambdaUnit:ℝ)^2 ≤
      ((tightBase:ℝ)+1)*massBot*(lambdaN k:ℝ)^2 := by exact_mod_cast (check_weights k).2.2.2
  norm_num only [tightBase,Nat.cast_pow,Nat.cast_ofNat,show (10:ℕ)^14-1 = 99999999999999 by decide] at hl hu
  have hd : 0 < (massBot:ℝ) := by norm_num [massBot,normalScale,acc]
  have ha : 0 < (lambdaUnit:ℝ)^2 := by norm_num [lambdaUnit]
  obtain ⟨he,hf⟩ := central_density k
  constructor
  · refine le_trans ?_ he
    rw [lam,div_pow,←mul_div_assoc,div_le_div_iff₀ ha hd]
    linarith only [hl]
  · refine hf.trans ?_
    rw [lam,div_pow,←mul_div_assoc,div_le_div_iff₀ hd ha]
    linarith only [hu]

theorem lam_checked (k : Fin 11) :
    |lam k^2-sourcePdf (cutRef (freeIndex k))| < sourcePdf (cutRef (freeIndex k))/10^13 := by
  obtain ⟨hl,hu⟩ := lam_center k
  rw [abs_lt]
  constructor <;> linarith only [hl,hu,sourcePdf_pos (cutRef (freeIndex k))]

end Wits.Gaussian.V13.FixedPath
