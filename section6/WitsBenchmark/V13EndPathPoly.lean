/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathExpect

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {L : (ℝ × ℝ → ℝ) → ℝ}

theorem evaluate (h : Law L) (F : ℝ × ℝ → ℝ)
    (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ c₃ c₄ : ℝ)
    (he : ∀ p, F p =
      a₀ + a₁ * mon 1 0 p + a₂ * mon 2 0 p +
      b₀ * mon 0 1 p + b₁ * mon 1 1 p + b₂ * mon 2 1 p +
      c₀ * mon 0 2 p + c₁ * mon 1 2 p + c₂ * mon 2 2 p +
      c₃ * mon 3 2 p + c₄ * mon 4 2 p) :
    L F = a₀ + a₁ * mom L 1 0 + a₂ * mom L 2 0 +
      b₀ * mom L 0 1 + b₁ * mom L 1 1 + b₂ * mom L 2 1 +
      c₀ * mom L 0 2 + c₁ * mom L 1 2 + c₂ * mom L 2 2 +
      c₃ * mom L 3 2 + c₄ * mom L 4 2 := by
  have ha {A : ℝ × ℝ → ℝ} {z : ℝ} (c : ℝ) (i j : ℕ)
      (hh : Continuous A ∧ L A = z) :
      Continuous (fun p => A p+c*mon i j p) ∧
      L (fun p => A p+c*mon i j p) = z+c*mom L i j := by
    have hu := continuous_const (y:=c) |>.mul (mon_cont i j)
    exact ⟨hh.1.add hu,(h.add A (fun p => c*mon i j p) hh.1 hu).trans
      (congrArg₂ (·+·) hh.2 (h.scale c _))⟩
  have h₀ : Continuous (fun _ : ℝ × ℝ => a₀) ∧ L (fun _ => a₀) = a₀ :=
    ⟨continuous_const,h.const _⟩
  have h₁ := ha a₂ 2 0 (ha a₁ 1 0 h₀)
  have h₂ := ha b₂ 2 1 (ha b₁ 1 1 (ha b₀ 0 1 h₁))
  have h₃ := ha c₂ 2 2 (ha c₁ 1 2 (ha c₀ 0 2 h₂))
  rw [funext he]
  exact (ha c₄ 4 2 (ha c₃ 3 2 h₃)).2

end Wits.Gaussian.V13.FixedPath
