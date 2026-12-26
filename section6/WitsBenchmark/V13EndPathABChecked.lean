/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathABBand

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Complex (I)
variable {ι : Type} [Fintype ι] {m U : ι → ℝ}
variable {x t y u w a b c l r : ℝ} {z : ℂ}

theorem moved_receiver_strip (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hz : |z.im| ≤ 0.084) :
    (0.22*(∑ j, ‖cWeight (moveM θ v) (moveU θ v) z j‖) <
      ‖cDensity (moveM θ v) (moveU θ v) z‖) ∧
    (cDensity (moveM θ v) (moveU θ v) z ≠ 0) ∧
    AnalyticAt ℂ (cReceiver (moveM θ v) (moveU θ v)) z ∧
    ‖cReceiver (moveM θ v) (moveU θ v) z‖ < 206 :=
  ⟨strip_modulus (moved_strip ht hv) hz,strip_nonzero (moved_strip ht hv) hz,
    strip_analytic (moved_strip ht hv) hz,receiver_modulus (moved_strip ht hv) hz⟩

theorem grid135_verified (ht : |θ-pinned| ≤ 0.000000035) (hu : |u| ≤ 45)
    (q : Bool) :
    |(∑ k ∈ retained135, rowPart q (gridFit θ) u (grid135 k))/135 -
      ∫ y, rowPart q (gridFit θ) u y| < 3.1/10^26 := by
  obtain ⟨F,D,h,hf⟩ := nominal_strip ht q u hu
  exact grid135_integral ht hu h hf

theorem phase_samples_verified (ht : |θ-pinned| ≤ 0.000000035) :
    (∀ i j, |val430 (g430 θ i j)-meshG θ i j| < 1/10^24) ∧
    (∀ k, |val430 (jump430 θ k)-costJump true θ k| < 1/10^24) ∧
    |val430 (force430 θ)-force0 θ| < 1/10^21 := by
  have ho := phase_grid_exact ht
  exact ⟨fun i j => (g430_short ht ho i j).trans_lt (by norm_num),
    jump430_short ht ho,force430_budget ht ho⟩

end Wits.Gaussian.V13.FixedPath
