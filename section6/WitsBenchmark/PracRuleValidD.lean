/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleP13
public import WitsBenchmark.PracRuleInf

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

set_option maxHeartbeats 20000000
set_option maxRecDepth 15000

theorem all_anchor : Checked cellsD := by
  refine ⟨by simp [cellsD,arcRows],?_⟩
  intro c hc
  rw [cellsD,List.mem_map] at hc
  obtain ⟨d,hd,rfl⟩ := hc
  simp only [arcRows,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [ValidCell,restoreCell,decimal,arcScale,center,half,boundedCoeffs,size,coeffMass,abs_div]

theorem anchor_quadrature :
    |optimal (aggregate estimate cellsD) - optimal (aggregate priceCell cellsD)| < 3/10^41 :=
  optimized_rule all_anchor

end Wits.Gaussian.Reference.Rule
