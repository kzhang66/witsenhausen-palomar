/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWFee2
public import WitsBenchmark.V14CP63Actual

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Flat
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 24000000
set_option maxRecDepth 65000
set_option Elab.async false
def Cell (A J Q C z w V : ℕ) : Prop :=
  width 5 < origin A ∧ 0 < z ∧ z ≤ 16000 ∧ w ≤ z ∧ (z-w)*25*5 ≤ z*86 ∧
  Numeric.Certified (25*(origin A-width 5)) (25*(origin A+J)) z ∧
  Numeric.Certified (25*(origin A-width 5)) (25*(origin A+0)) 1000 ∧
  Numeric.Certified (25*(origin A-0)) (25*(origin A+J)) w ∧
  V*unit ≤ 13690000*tally z 4196 4025 ∧
  (700000 ≤ V ∨ (Q ≤ 160 ∧ 25000*C+2*4025*25*Q ≤ 25*V+4025^2))

instance (A J Q C z w V : ℕ) : Decidable (Cell A J Q C z w V) := by unfold Cell;infer_instance

theorem row0_107 : Cell 0 107 122 170 8357 3045 510077 := by fee_decide [Cell]
theorem row0_122 : Cell 0 122 131 170 10621 4024 581697 := by fee_decide [Cell]
theorem row0_131 : Cell 0 131 137 170 12267 4736 627453 := by fee_decide [Cell]
theorem row0_137 : Cell 0 137 141 170 13507 5272 659221 := by fee_decide [Cell]
theorem row0_141 : Cell 0 141 143 170 14405 5660 681002 := by fee_decide [Cell]
theorem row0_143 : Cell 0 143 145 170 14876 5864 692055 := by fee_decide [Cell]
theorem row0_145 : Cell 0 145 182 170 15364 6075 703258 := by fee_decide [Cell]
theorem row7_107 : Cell 7 107 128 220 11476 3795 606024 := by fee_decide [Cell]
theorem row7_128 : Cell 7 128 182 220 16000 5728 717497 := by fee_decide [Cell]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Flat
