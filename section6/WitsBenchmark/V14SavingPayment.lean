/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingHardSummary
public import WitsBenchmark.V14SavingPureAssess

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price

def asDyadic (y : ℕ) := (y:ℝ)/4611686018427387904
def payment (n : ℕ) :=
  let h := (choice n:ℝ)/40
  (1-asDyadic (L n))*((V (row n):ℝ)/100) - asDyadic (P n)
    - 0.08*h*(((D (row n):ℝ)+1)/40-asDyadic (M n))
    - 0.04*h^2 - asDyadic (B n)

theorem final_operands (n : ℕ) (h : Sound n) :
    0.0012439 < asDyadic (floorVal n) ∧ asDyadic (floorVal n) ≤ payment n := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hp,hm⟩ := h
  constructor
  · have hh : (5736532113618879:ℝ) ≤ floorVal n := by exact_mod_cast hm
    unfold asDyadic
    linarith only [hh]
  · have he : 400*(L n:ℝ)*V (row n)+40000*((P n:ℝ)+B n)+
         2*(choice n:ℝ)*((D (row n):ℝ)+1)*(scale:ℝ)+
         choice n*(choice n:ℝ)*scale+40000*floorVal n ≤
        400*(scale:ℝ)*V (row n)+80*(choice n:ℝ)*M n := by exact_mod_cast hp
    unfold payment asDyadic
    norm_num [scale] at he
    dsimp only
    linarith only [he]

theorem minimum_value :
    asDyadic (floorVal 1) = (5736532113618879:ℝ)/4611686018427387904 ∧
    0.001243912116023690 < asDyadic (floorVal 1) ∧
    asDyadic (floorVal 1) < 0.001243912116023691 := by
  rw [attained]
  norm_num [asDyadic]

theorem lower_found (n : ℕ) (h : Sound n) :
    asDyadic (floorVal 1) ≤ asDyadic (floorVal n) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hm⟩ := h
  rw [attained]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (by norm_num)

end Hard.Price
end Wits.Gaussian.V14.Saving
