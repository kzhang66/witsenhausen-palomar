/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathABDecay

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
open Wits.Gaussian.V13.Discrete
variable {F : ℂ → ℂ} {A B D M W : ℝ}

theorem strip_band (h : StripData m U) (hu : |u| ≤ 45) (q : Bool) :
    Band (stripRow q m U u) (1/0.084) (10^5) (600000*Real.exp (u^2)) where
  large := by norm_num
  pos := by norm_num
  decay := by positivity
  analytic := by
    intro x t ht
    rw [one_div_one_div] at ht
    exact stripRow_analytic h (z:=yStrip x t) (by rwa [(yStrip_values _ _).2]) u q
  tail := by
    intro x t ht
    rw [one_div_one_div] at ht
    exact (strip_dominance h hu ht q x).trans (poly_decay u x)
  bound := by
    intro t ht
    rw [one_div_one_div] at ht
    exact stripRow_integral h hu ht q

theorem nominal_strip (ht : |θ-pinned| ≤ 0.000000035) : StripRows θ := by
  intro q u hu
  refine ⟨_,_,strip_band (actual_nominal ht) hu q,?_⟩
  intro y
  rw [stripRow,receiver_real_line,part_cast,integrandC]

theorem phase_grid_exact (ht : |θ-pinned| ≤ 0.000000035) : Observed135 θ :=
  observed135_of_strip ht (nominal_strip ht)

end Wits.Gaussian.V13.FixedPath
