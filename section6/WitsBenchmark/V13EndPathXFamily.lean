/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathXMove

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {n m k : ℕ} {x t : ℝ} {a : ℕ → ℝ}

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

theorem profile_smooth (θ : ℝ) (i : Fin 13) : ContDiff ℝ 1 (realSignal θ i) := by
  have hs (n : ℕ) : ContDiff ℝ 1 (cheb n) := by
    induction n using Nat.twoStepInduction with
    | zero => exact contDiff_const
    | one => exact contDiff_id
    | more n ih ik =>
      simp only [show cheb (n+2) = fun x => 2*x*cheb (n+1) x-cheb n x by funext;rw [cheb]]
      exact (((contDiff_const.mul contDiff_id).mul ik).sub ih)
  have hc : ContDiff ℝ 1 (cellSeries θ i) := by
    unfold cellSeries
    exact ContDiff.sum fun j _ => contDiff_const.mul (hs _)
  exact hc.comp (show ContDiff ℝ 1 (localZ θ i) by
    exact ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _).sub contDiff_const)

def trialCells (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) : Cell where
  l := phaseCut θ i.castSucc
  r := phaseCut θ i.succ
  vl := v i.castSucc
  vr := v i.succ
  u := realSignal θ i
  hu := (profile_smooth θ i).continuous
  q := lifted v i

theorem trial_joined (h₀ : v 0 = 0) (h₁ : v 13 = 0) (θ : ℝ) :
    Joined (n:=12) (trialCells θ v) := ⟨h₀,h₁,fun _ => rfl,fun _ => rfl⟩

theorem small_part (hv : ∀ i, |v i| ≤ 0.002) (hx : x ∈ Icc (0:ℝ) 1) :
    ∀ j, |x*v j| ≤ 0.002 := by
  intro j
  rw [abs_mul,abs_of_nonneg hx.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans (hv _)

theorem trial_width (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ i, |v i| ≤ 0.002)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (i : Fin 13) :
    left (trialCells θ v i) x < right (trialCells θ v i) x :=
  proper_interval ht (v:=fun j => x*v j) (small_part hv hx) i

theorem trial_post (θ : ℝ) (v : Fin 14 → ℝ) :
    postAt (trialCells θ v) sourcePdf 0 = nominalReceiver θ := by
  funext y
  simp only [postAt,receiver,linear,total,slab,left,right,cut,inside,Flow.density,zed,
    val,trialCells,zero_mul,add_zero,sub_zero,nominalReceiver]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr ?_
    intro x _
    ring
  · refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr ?_
    intro x _
    exact mul_comm _ _

end Wits.Gaussian.V13.FixedPath
