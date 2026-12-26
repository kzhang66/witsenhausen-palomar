/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathACSeam

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

open Metric
variable {f : ℂ → ℝ → ℂ} {R M : ℝ}

def truncForce (θ : ℝ) := (cForce θ).re

theorem cForce_bound (ht : phaseOk τ) : ‖cForce τ‖ ≤ 6456000 := by
  rw [cForce]
  have hb := (norm_sum_le Finset.univ (fun i => cBody i τ)).trans
    (Finset.sum_le_sum fun i _ => cBody_bound ht i)
  have hs := (norm_sum_le Finset.univ (fun k => cSeam k τ)).trans
    (Finset.sum_le_sum fun k _ => cSeam_bound ht k)
  refine (norm_add_le _ _).trans ((add_le_add hb hs).trans ?_)
  norm_num

theorem truncForce_disk : PhaseDisk truncForce :=
  disk_rescale (G:=cForce) (fun _ ht => cForce_diff ht)
    (fun _ ht => (cForce_bound ht).trans (by norm_num)) fun _ _ => rfl

theorem phase_analytic_at {g : ℂ → ℂ} (hd : ∀ z, regularPhase true z → DifferentiableAt ℂ g z)
    (ht : phaseOk τ) : AnalyticAt ℂ g τ := by
  obtain ⟨r,hr,hb⟩ := phase_tube (phase_regular ht true)
  exact DifferentiableOn.analyticAt (s:=ball τ r)
    (fun z hz => (hd z (hb z (ball_subset_closedBall hz))).differentiableWithinAt)
    (ball_mem_nhds _ hr)

theorem cForce_analytic (ht : phaseOk τ) : AnalyticAt ℂ cForce τ := by
  have hd : ∀ z : ℂ, regularPhase false z → (∀ i, diskLength i z ≠ 0) →
      DifferentiableAt ℂ cForce z := by
    intro z hr hl
    have hb (i : Fin 13) : DifferentiableAt ℂ (cBody i) z := by
      obtain ⟨r,hr',hb⟩ := phase_tube hr
      have he := (disk_derivatives i z 0).1.continuousAt.eventually_ne (hl i)
      obtain ⟨R,hR,ha⟩ := nhds_basis_closedBall.mem_iff.mp
        (inter_mem (closedBall_mem_nhds z hr') he)
      exact phase_diff_integral (f:=cBodyRow i) (by norm_num) hR
        (cBodyRow_cont (fun _ hp => hb _ (ha hp.1).1) (fun _ hp => (ha hp.1).2))
        fun s hs x _ => cBodyRow_diff (hb _ (ha hs).1) (ha hs).2 x
    have hs (k : Fin 12) : DifferentiableAt ℂ (cSeam k) z := by
      have hn := (disk_derivatives k.castSucc z 1).2.2.1.differentiableAt
      have hv := (phaseOp_diff (g:=phaseD) (indexCut k.succ.castSucc) (ph_second z)).differentiableAt
      exact ((((hn.pow 2).div_const _).neg.cexp).const_mul _).mul (hv.mul (cJump_diff hr k))
    unfold cForce
    exact (DifferentiableAt.fun_sum fun i _ => hb i).add (DifferentiableAt.fun_sum fun k _ => hs k)
  obtain ⟨r,hr,hb⟩ := phase_tube (phase_regular ht false)
  have he : ∀ᶠ z in 𝓝 τ, ∀ i, diskLength i z ≠ 0 :=
    eventually_all.mpr fun i => (disk_derivatives i τ 0).1.continuousAt.eventually_ne
      (length_nonzero ht i)
  exact DifferentiableOn.analyticAt
    (s:=closedBall τ r ∩ {z | ∀ i, diskLength i z ≠ 0})
    (fun z hz => (hd z (hb z hz.1) hz.2).differentiableWithinAt)
    (inter_mem (closedBall_mem_nhds τ hr) he)

end Wits.Gaussian.V13.FixedPath
