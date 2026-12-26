/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeMatrixEnvelope_M
public import WitsBenchmark.V14BridgeMatrixSpread

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Packet
namespace Signal
variable {g l v w M h y : ℝ}
def changeLimit (v h y : ℝ) :=
  |h| * envelope v y + (spread v h y + h^2/2 * φ v y)
def remainder (M v h y : ℝ) :=
  M^2 * spread v h y + 2*M*|h| *changeLimit v h y + h^2*φ (v+h) y

theorem envelope_abs (v y : ℝ) : |y-v| * φ v y ≤ envelope v y := by
  apply mul_le_mul_of_nonneg_right _ (phi_pos v y).le
  nlinarith only [sq_nonneg (|y-v|-1),sq_abs (y-v)]

theorem change_bound (v h y : ℝ) :
    |φ (v+h) y - φ v y| ≤ changeLimit v h y := by
  have he : φ (v+h) y - φ v y =
      h*((y-v)*φ v y) + (spread v h y - h^2/2 * φ v y) := by unfold spread;ring
  rw [he]
  apply (abs_add_le _ _).trans
  unfold changeLimit
  refine add_le_add ?_ ?_
  · rw [abs_mul,abs_mul,abs_of_pos (phi_pos v y)]
    exact mul_le_mul_of_nonneg_left (envelope_abs v y) (abs_nonneg _)
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (spread_pos v h y),
    abs_of_nonneg (mul_nonneg (by positivity) (phi_pos v y).le)])

theorem remainder_pos (Mnon : 0 ≤ M) (v h y : ℝ) : 0 ≤ remainder M v h y :=
  add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (spread_pos ..))
    (mul_nonneg (by positivity) ((abs_nonneg _).trans (change_bound ..))))
      (mul_nonneg (sq_nonneg _) (phi_pos ..).le)

theorem remainder_mass (M v h : ℝ) :
    Integrable (remainder M v h) ∧
    (∫ y, remainder M v h y) = h^2*(1+M^2/2+2*M*(1+|h|)) := by
  have ha := (moving_mean v h).1
  have hb := (average v).1
  have hc := (one_gain v).1
  have hd := (one_gain (v+h)).1
  have hm : Integrable (changeLimit v h) :=
    (hb.const_mul _).add (ha.add (hc.const_mul _))
  have he : (∫ y, changeLimit v h y) = |h|+h^2 := by
    unfold changeLimit
    have hy : Integrable (fun y => spread v h y+h^2/2*φ v y) := ha.add (hc.const_mul _)
    rw [integral_add (hb.const_mul _) hy,integral_const_mul,
      integral_add ha (hc.const_mul _),integral_const_mul,(average _).2,(moving_mean _ _).2,(one_gain _).2]
    ring
  refine ⟨((ha.const_mul _).add (hm.const_mul _)).add (hd.const_mul _),?_⟩
  unfold remainder
  have hi : Integrable (fun y => M^2*spread v h y+2*M*|h| *changeLimit v h y) := (ha.const_mul _).add (hm.const_mul _)
  rw [integral_add hi (hd.const_mul _),
    integral_add (ha.const_mul _) (hm.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,(moving_mean _ _).2,he,(one_gain _).2]
  linear_combination (2*M)*(sq_abs h)
end Signal
end Wits.Gaussian.V14.RayProof
