/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathYWeights

@[expose] public section

/-! ### V13EndPathYCentre -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


theorem normal_bracket :
    (normalN:ℝ)/normalScale ≤ unitFactor ∧ unitFactor ≤ ((normalN:ℝ)+1)/normalScale := by
  have hp : (0:ℝ) < normalScale := by norm_num [normalScale]
  rw [div_le_iff₀ hp,le_div_iff₀ hp]
  obtain ⟨hl,hu⟩ := Discrete.normal_units
  norm_num [Discrete.cMin,Discrete.cMax,Discrete.units,normalN,normalScale] at *
  constructor <;> linarith only [hl,hu]

theorem central_exponent (k : Fin 11) :
    ((eRange k).1:ℝ)/acc ≤ sourceShape (cutRef (freeIndex k)) ∧
      sourceShape (cutRef (freeIndex k)) ≤ ((eRange k).2:ℝ)/acc := by
  have he := exp_two_sided (check_weights k).2.1 80
  have ha : (2:ℝ)^80*(-((eTop k:ℝ)/denominator eBot)) = -(cutRef (freeIndex k)^2/50) := by
    unfold denominator eBot eTop cutRef
    push_cast
    rw [Nat.cast_natAbs,Int.cast_abs,sq_abs]
    have hs := arith_scale
    field_simp
    ring
  rw [ha] at he
  exact he

theorem central_density (k : Fin 11) :
    (centralMin k:ℝ)/massBot ≤ sourcePdf (cutRef (freeIndex k)) ∧
    sourcePdf (cutRef (freeIndex k)) ≤ (centralMax k:ℝ)/massBot := by
  obtain ⟨hl,hu⟩ := normal_bracket
  obtain ⟨he,hf⟩ := central_exponent k
  have hn := norm_pos
  have ha := acc_real
  have hs : (0:ℝ) < normalScale := by norm_num [normalScale]
  have hm : 0 ≤ sourceShape (cutRef (freeIndex k)) := (Real.exp_pos _).le
  unfold sourcePdf
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul (div_le_div_of_nonneg_right hl
      (by norm_num : (0:ℝ)≤5)) he (by positivity) (by positivity))
    unfold centralMin massBot
    push_cast
    norm_num [normalScale,acc]
    ring
  · refine (mul_le_mul (div_le_div_of_nonneg_right hu (by norm_num : (0:ℝ)≤5))
      hf hm (by positivity)).trans_eq ?_
    unfold centralMax massBot
    push_cast
    norm_num [normalScale,acc]
    ring

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathYFrobFile -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
def qInt (i : Fin 13) (k : Fin 11) := (atIndex (liftRows i) k.val).natAbs
def qScale : ℕ := 10^10
def qEntryN (i : Fin 13) (k : Fin 11) :=
  EqualMix.up (4*hiN i*qInt i k^2*lambdaUnit^2*qScale)
    (50*unitsH*liftScale^2*lambdaN k^2)
def qRowN (i : Fin 13) := ∑ k, qEntryN i k

theorem check_frob : 100*(∑ i, qRowN i) < 624*qScale := by decide +kernel

theorem check_map : ∀ k : Fin 11, (freeIndex k).val ≠ 0 ∧
    (freeIndex k).val ≠ 7 ∧ (freeIndex k).val ≠ 13 := by decide +kernel

theorem check_differences : ∀ i j : Fin 13, ∀ k : Fin 11,
    (atIndex (liftRows i) k.val-atIndex (liftRows j) k.val).natAbs*lambdaUnit <
      (133*10^6)*liftScale*lambdaN k := by decide +kernel

end Wits.Gaussian.V13.FixedPath
end
end
