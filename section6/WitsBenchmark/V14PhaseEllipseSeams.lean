/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseFlow
public import WitsBenchmark.V14PhaseEllipseFinite
public import WitsBenchmark.V13EndPathYEnclosures

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ t : ℝ} {v : Fin 14 → ℝ}

def seamPoint (θ : ℝ) (w : Fin 14 → ℝ) (j : Fin 12) :=
  displaced θ w j.succ.castSucc

def seamB (θ : ℝ) (w : Fin 14 → ℝ) (j : Fin 12) (l : Fin 11) :=
  let x := seamPoint θ w j
  bColumn θ w j.castSucc l x (raised θ w j.castSucc x) -
  bColumn θ w j.succ l x (raised θ w j.succ x)

def seamDelta (θ : ℝ) (w : Fin 14 → ℝ) (j : Fin 12) :=
  let x := seamPoint θ w j
  let u := raised θ w j.castSucc x
  let U := raised θ w j.succ x
  0.04*(U-u) + (rowSlope 0.04 (fitted θ w) x u*deriv (realSignal θ j.castSucc) x -
    rowSlope 0.04 (fitted θ w) x U*deriv (realSignal θ j.succ) x)

def seamColumn (θ : ℝ) (w : Fin 14 → ℝ) (k l : Fin 11) :=
  seamB θ w (adjacent k) l + if l=k then seamDelta θ w (adjacent k)/lam k else 0

def seamMatrix (θ : ℝ) (v w : Fin 14 → ℝ) (k l : Fin 11) :=
  sourcePdf (seamPoint θ v (adjacent k))/lam k*seamColumn θ w k l

theorem seam_linear (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (h₇ : v 7 = 0) (ha : t ∈ Icc (0:ℝ) 1) (j : Fin 12) :
    bCut (n:=12) (trialCells θ v) sourcePdf 0.04 t j =
    (∑ l, seamB θ (along v t) j l*scaledVel v l) +
      seamDelta θ (along v t) j*v j.succ.castSucc := by
  let x := seamPoint θ (along v t) j
  unfold bCut
  dsimp only
  rw [trial_value,trial_value]
  have hr : postAt (trialCells θ v) sourcePdf t = fitted θ (along v t) :=
    funext fun y => trial_receiver θ v t y
  rw [hr]
  have he (i : Fin 13) :
      bRow (n:=12) (trialCells θ v) sourcePdf 0.04 t (left (trialCells θ v j.succ) t)
        ((trialCells θ v i).u (left (trialCells θ v j.succ) t)) (trialCells θ v i).q =
      ∑ l, bColumn θ (along v t) i l x (raised θ (along v t) i x)*scaledVel v l :=
    bRow_linear ht hv h₇ ha i x
  rw [he j.castSucc,he j.succ]
  simp only [seamB,seamDelta,sub_mul,Finset.sum_sub_distrib]
  change 0.04*(_ - _)*v j.succ.castSucc + _ - _ + v j.succ.castSucc*(_ - _) = _
  simp only [x,seamPoint,trialCells,left,V13.Flow.cut,displaced,along]
  ring

theorem seam_cover (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (h₇ : v 7 = 0) (ha : t ∈ Icc (0:ℝ) 1) (k : Fin 11) :
    bCut (n:=12) (trialCells θ v) sourcePdf 0.04 t (adjacent k) =
      ∑ l, seamColumn θ (along v t) k l*scaledVel v l := by
  rw [seam_linear ht hv h₇ ha]
  simp only [seamColumn,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [adjacent,(free_cover k).2.2,scaledVel,←mul_assoc,div_mul_cancel₀ _ (lam_pos k).ne']

theorem seam_sum (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (h₇ : v 7 = 0) (ha : t ∈ Icc (0:ℝ) 1) (s : ℝ) :
    (∑ j, atCut (n:=12) (trialCells θ v) sourcePdf s j*
        bCut (n:=12) (trialCells θ v) sourcePdf 0.04 t j) =
      quad11 (seamMatrix θ (along v s) (along v t)) (scaledVel v) := by
  let b := fun j => sourcePdf (seamPoint θ (along v s) j)*
    bCut (n:=12) (trialCells θ v) sourcePdf 0.04 t j
  refine Eq.trans ?_ ((edge_linear v h₇ b).symm.trans ?_)
  · refine Finset.sum_congr rfl fun j _ => ?_
    unfold b atCut
    rw [mul_comm (sourcePdf _) _,mul_assoc]
    rfl
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold b
  rw [seam_cover ht hv h₇ ha]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold seamMatrix
  ring

end Ellipse

end Wits.Gaussian.V14.Phase
