/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseRowsSize
public import WitsBenchmark.V14PhaseEllipseContinuousSize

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

variable {θ : ℝ} {w v : Fin 14 → ℝ}

def gColumn (θ : ℝ) (w : Fin 14 → ℝ) (i : Fin 13) (k : Fin 11) :=
  realG (unitLift i k) (fitted θ w) (fun y => trueH θ w y i k)

def bulkColumn (θ : ℝ) (w : Fin 14 → ℝ) (i : Fin 13) (k : Fin 11) (q : Bool) :=
  if q then gColumn θ w i k else fun _ : ℝ => unitLift i k

theorem unitLift_limit (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (i : Fin 13) (k : Fin 11) : |unitLift i k| ≤ 10^8 := by
  have hl : (liftBound i:ℝ)*10 ≤ 11*liftScale := by exact_mod_cast (row_file i).2.2
  have hj : qInt i k ≤ liftBound i :=
    Finset.single_le_sum (f:=fun j : Fin 11 => (atIndex (liftRows i) j.val).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hj' : (qInt i k:ℝ) ≤ liftBound i := by exact_mod_cast hj
  have hq : |qLift i k| ≤ 1.1 := by
    rw [q_abs,div_le_iff₀ lift_scale_pos]
    linarith only [hl,hj']
  rw [unitLift,abs_div,abs_of_pos (lam_pos k),div_eq_mul_inv]
  exact (mul_le_mul hq (moved_cut_box ht hv k).2.1.le
    (inv_pos.mpr (lam_pos k)).le (by norm_num)).trans (by norm_num)

theorem bulk_analytic (ht : |θ-pinned| ≤ 0.000000035) (hw : ∀ j, |w j| ≤ 0.002)
    (i : Fin 13) (k : Fin 11) (q : Bool) : AnalyticColumn (bulkColumn θ w i k q) := by
  have hq := unitLift_limit ht hw i k
  cases q
  · refine ⟨fun _ => (unitLift i k:ℂ),differentiable_const _,fun _ => rfl,?_⟩
    intro _ _ _
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hq.trans (by norm_num)
  exact analytic_g hq (fitted_continuous ht hw) (trueH_continuous ht hw i k)
    (true_bound ht hw) (fun y => trueH_size ht hw y i k)

def profileProduct (θ : ℝ) (w : Fin 14 → ℝ) (q : Bool) (k l : Fin 11) (i : Fin 13) (u : ℝ) :=
  bulkColumn θ w i k q u * gColumn θ w i l u

/-- The test cells and the receiver may move independently. Both matrices are
integrated as analytic products, before taking any node-wise absolute values. -/
theorem final_matrix_pad (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hw : ∀ j, |w j| ≤ 0.002) (q : Bool) (k l : Fin 11) :
    |(∑ i, mixedIntegral θ v w i (profileProduct θ w q k l i)) -
      ∑ i, mixedMesh θ v w i (profileProduct θ w q k l i)| < 1/10^24 := by
  rw [abs_sub_comm,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  have hh (i : Fin 13) :=
    product_source_rule ht hv hw i (bulk_analytic ht hw i k q) (bulk_analytic ht hw i l true)
  refine lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => (hh i).le)) ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

end Ellipse

end Wits.Gaussian.V14.Phase
