/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathXWeighted

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {n m k : ℕ} {x t : ℝ} {a : ℕ → ℝ}

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

def fixedRow (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  rowSlope 0.04 (nominalReceiver θ) x (realSignal θ i x)

def fixedArea (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) :=
  ∫ x in displaced θ v i.castSucc..displaced θ v i.succ, fixedRow θ i x^2*sourcePdf x

theorem cell_back (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (x : ℝ) :
    pointW (phaseCut θ) i (localZ θ i x) = x := by
  have hp := width_pos ht i
  have he := (point_identity θ i (localZ θ i x)).1
  have hh : phaseLength θ i/2*(localZ θ i x+1) = x-phaseCut θ i.castSucc := by
    rw [localZ,sub_add_cancel]
    field_simp
  linarith only [he,hh]

theorem nominal_coordinate (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (z : ℝ) :
    weightedField θ i z^2 =
      phaseLength θ i/2*(fixedRow θ i (pointW (phaseCut θ) i z)^2*
      sourcePdf (pointW (phaseCut θ) i z)) := by
  have hh : nominalReceiver θ = fitted0 θ := funext (fit_is_physical ht)
  rw [weighted_square ht,sourceTest,if_pos rfl,fixedRow,from_cell ht,hh]
  change (phaseLength θ i/2*sourcePdf (pointW (phaseCut θ) i z))*rowG (fitted0 θ) θ i z ^ 2 =
    phaseLength θ i/2*(rowG (fitted0 θ) θ i z ^ 2*sourcePdf (pointW (phaseCut θ) i z))
  ring

theorem nominal_area (ht : |θ-pinned| ≤ 0.000000035) (p q : ℝ) (i : Fin 13) :
    squareW (weightedField θ i) p q =
      ∫ x in pointW (phaseCut θ) i p..pointW (phaseCut θ) i q,
        fixedRow θ i x^2*sourcePdf x := by
  let f := fun x => fixedRow θ i x^2*sourcePdf x
  let a := phaseLength θ i/2
  let b := (phaseCut θ i.succ+phaseCut θ i.castSucc)/2
  have hp := width_pos ht i
  have ha : a ≠ 0 := by unfold a;positivity
  calc
    _ = ∫ x in p..q, a*f (a*x+b) :=
      intervalIntegral.integral_congr (fun x _ => nominal_coordinate ht i x)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_add f ha,
        smul_eq_mul,mul_inv_cancel_left₀ ha]
      rfl

end Wits.Gaussian.V13.FixedPath
