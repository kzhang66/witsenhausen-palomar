/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeJointData

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
set_option maxRecDepth 22000
set_option maxHeartbeats 8600000
variable {T h : ℝ → ℝ} {θ x : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}

theorem evaluated {α : Type} (d : α) (x : ℝ) (u : α → ℝ) (xs : List α) (k : ℕ) :
    Outer.evaluate x u k xs =
    ∑ j ∈ Finset.range xs.length, V13.FixedPath.cheb (k+j) x * u (xs.getD j d) := by
  induction xs generalizing k with
  | nil => simp [Outer.evaluate]
  | cons c cs ih =>
    rw [Outer.evaluate,chebyshev,ih,List.length_cons,Finset.sum_range_succ',add_comm]
    simp only [Nat.add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show k+1+i = k+(i+1) by omega]
    rfl

theorem curves (C : List ℤ) (hl : C.length = 21) (x : ℝ) :
    Outer.curve C x = arcSeries C x := by
  unfold Outer.curve arcSeries
  rw [evaluated 0,hl,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.zero_add,Outer.ordinate,←mul_div_assoc,mul_comm]
  rfl

theorem cuts_eq (θ : ℝ) : Outer.Debit.refcut θ = phaseCut θ := by
  funext i
  rw [Outer.Debit.refcut,Outer.Local13.location,(same_knots i).1,
    curves _ (same_knots i).2]
  rfl

theorem trial_eq (i : Fin 13) (θ z : ℝ) :
    Outer.trial (Outer.Local13.cells i) (Outer.Local13.argument θ) z = cellSeries θ i z := by
  rw [Outer.trial,evaluated [],(same_tables i).1,cellSeries,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.zero_add,((same_tables i).2 k).1,mul_comm]
  exact congrArg (fun a => a*V13.FixedPath.cheb k.val z)
    (curves _ ((same_tables i).2 k).2.1 _)

theorem local_eq (θ : ℝ) (i : Fin 13) (x : ℝ) :
    localPoly Outer.Local13.cells (Outer.Local13.argument θ) (refcut θ) i x =
      realSignal θ i x := by
  rw [localPoly,trial_eq,cuts_eq]
  rfl

def moves (θ : ℝ) (c : Fin 14 → ℝ) (i : Fin 14) := c i - refcut θ i

theorem reroute (θ : ℝ) (c : Fin 14 → ℝ) :
    displaced θ (moves θ c) = c := by
  funext i
  rw [displaced,moves,cuts_eq,add_sub_cancel]

theorem shifts (c : Fin 14 → ℝ) (θ : ℝ) (i : Fin 13) :
    shift c (refcut θ) i = lifted (moves θ c) i := by
  unfold shift Outer.Lift.shift lifted
  apply Finset.sum_congr rfl
  intro k _
  rw [((same_tables i).2 k).2.2,liftScale,Nat.cast_pow,Nat.cast_ofNat,div_mul_eq_mul_div]
  rfl

end Wits.Gaussian.V14.Inward.Reach.Joint
