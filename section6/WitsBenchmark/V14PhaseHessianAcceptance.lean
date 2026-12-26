/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseHessianBook_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath
namespace Hessian
open V11 V13.Flow Ellipse
open Reference.Rule (floor_divided)
variable {x a b r t u y z : ℝ}


structure Cover (θ : ℝ) (v w : Fin 14 → ℝ) (b : Book) : Prop where
  gradient : ∀ i j l, pair (b.gradient i j l)
    (rawNodes θ v w i j l*matrixUnit) (errorPad*matrixUnit)
  weightsQ : ∀ i j k, captures (b.weightsQ i j k)
    (weights θ v i j*unitLift i k*matrixUnit)
  cut : ∀ k l, pads (b.cut k l)
    (sourcePdf (seamPoint θ v (adjacent k))/lam k*rawSeamColumn θ w k l*(matrixUnit:ℝ)^2)
    (sourcePdf (seamPoint θ v (adjacent k))/lam k*seamPad k l*(matrixUnit:ℝ)^2)

variable {θ : ℝ} {v w : Fin 14 → ℝ} {b : Book}

theorem unit_positive : (0:ℝ) < matrixUnit := by norm_num [matrixUnit]

theorem covered_cross (h : Cover θ v w b) (k l : Fin 11) :
    pads (b.load k l) (rawCross θ v w k l*(matrixUnit:ℝ)^2)
      (crossPad θ v k l*(matrixUnit:ℝ)^2) := by
  rw [Book.load,rawCross,crossPad,add_mul,add_mul]
  apply add_pads _ (h.cut k l)
  simp only [Finset.sum_mul]
  exact sum_pads fun i => sum_pads fun j =>
    pair_mul (h.weightsQ i j k) (h.gradient i j l)

theorem covered_N (h : Cover θ v w b) (k l : Fin 11) :
    nodeForm barMass (rawUpper θ v w) k l*(matrixUnit:ℝ)^2*massUnit160 ≤ b.square k l := by
  have hm : (0:ℝ)<massUnit160 := by norm_num [massUnit160]
  simp only [nodeForm,Book.square,Nat.cast_sum,Nat.cast_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hn : 0 ≤ rawUpper θ v w i j l * matrixUnit := by
    unfold rawUpper errorPad
    positivity
  have h₀ := mul_le_mul (pair_cap (h.gradient i j k)) (pair_cap (h.gradient i j l))
    hn (Nat.cast_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg _))
  unfold barMass rawUpper
  apply le_of_eq
  field_simp

theorem certify_N (h : Cover θ v w b) (p : Ledger b) (k l : Fin 11) :
    nodeForm barMass (rawUpper θ v w) k l ≤ valueMat (get11 outerN) k l := by
  have hm : (0:ℝ)<massUnit160 := by norm_num [massUnit160]
  have hh : (b.square k l:ℝ) ≤ (get11 outerN k l:ℝ)*matrixUnit*massUnit160 := by
    exact_mod_cast p.gram k l
  rw [valueMat,le_div_iff₀ unit_positive]
  apply le_of_mul_le_mul_right _ (mul_pos unit_positive hm)
  linarith only [covered_N h k l,hh]

theorem certified (h : Cover θ v w b) (p : Ledger b) : GridEnclosures θ v w := by
  refine ⟨certify_N h p,?_⟩
  intro k l
  have h₁ : (get11 crossLo k l:ℝ)*matrixUnit ≤ below (b.load k l) := by
    simpa only [lowZ,below,Int.cast_mul,Int.cast_sub,Int.cast_natCast] using
      (Int.cast_le (R:=ℝ)).mpr (p.lower k l)
  have h₂ : above (b.load k l) ≤ (get11 crossHi k l:ℝ)*matrixUnit := by
    simpa only [highZ,above,Int.cast_mul,Int.cast_sub,Int.cast_natCast] using
      (Int.cast_le (R:=ℝ)).mpr (p.higher k l)
  have hc := covered_cross h k l
  rw [valueMat,valueMat,div_le_iff₀ unit_positive,le_div_iff₀ unit_positive]
  constructor
  · apply le_of_mul_le_mul_right _ unit_positive
    linarith only [h₁,hc.1.1]
  apply le_of_mul_le_mul_right _ unit_positive
  linarith only [h₂,hc.2.2]

end Hessian
end Wits.Gaussian.V14.Phase
