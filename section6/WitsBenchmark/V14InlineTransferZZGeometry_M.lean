/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14InlineTransferZZMaps

@[expose] public section

/-! ### V14InlineTransferZZGeometry -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Outer Local13 Debit Rows.Thirteen
namespace Rebase

def argument0 (i : Fin 7) (b : Bool) (x : ℝ) :=
  (2*X*x-(start i b:ℝ)-stop i b)/((stop i b:ℝ)-start i b)
def support (i : Fin 7) (b : Bool) := Icc ((start i b:ℝ)/X) ((stop i b:ℝ)/X)
def continued94 (p : Reference.Piece) (x : ℝ) :=
  evaluate ((2*x-p.1-p.2.1)/(p.2.1-p.1)) id 0 p.2.2

variable (i : Fin 7) (b : Bool) (x : ℝ)
theorem X_pos : 0 < (X:ℝ) := by norm_num [X]
theorem Y_pos : 0 < (Y:ℝ) := by norm_num [Y]

theorem support_chart {x : ℝ} (hx : x ∈ support i b) : |argument0 i b x| ≤ 1 := by
  have hp : (start i b:ℝ) < stop i b := by exact_mod_cast (ranges i b).2.2.1
  have hl := (div_le_iff₀ X_pos).mp hx.1
  have hr := (le_div_iff₀ X_pos).mp hx.2
  rw [argument0,abs_div,abs_of_pos (sub_pos.mpr hp),div_le_iff₀ (sub_pos.mpr hp),abs_le]
  constructor <;> linarith only [hl,hr]

theorem rescale (i : Fin 7) (b : Bool) (x : ℝ) (l r s : ℤ) :
    point ⟨s*(start i b+stop i b)-l-r,s*(stop i b-start i b),r-l⟩ (argument0 i b x) =
      (2*(s:ℝ)*x-(l:ℝ)/X-(r:ℝ)/X)/((r:ℝ)/X-(l:ℝ)/X) := by
  have hp : (start i b:ℝ) < stop i b := by exact_mod_cast (ranges i b).2.2.1
  have hx := X_pos
  unfold point argument0
  dsimp
  push_cast
  rw [← sub_div,div_div_eq_mul_div]
  congr 1
  field_simp [(sub_pos.mpr hp).ne']
  ring

theorem ref_change : point (refMap i b) (argument0 i b x) =
    (2*x-(ref i).1-(ref i).2.1)/((ref i).2.1-(ref i).1) := by
  rw [←reference i]
  simpa only [Int.cast_one,one_mul,mul_one,refMap] using
    rescale i b x (boundaries i.castSucc) (boundaries i.succ) 1

theorem phase_cut (j : Fin 14) : (L j:ℝ)/X = refcut phase j := by
  unfold refcut location curve
  rw [show argument phase = 0 by norm_num [argument,phase],packed_value]
  simp only [L,Int.cast_mul,cheb,one_mul,zero_mul,add_zero]
  rw [show X/(Outer.scale:ℤ) = 1250000000000 by decide +kernel]
  norm_num [X,ordinate,Outer.scale]
  ring

theorem arc_change :
    point (arcMap i b) (argument0 i b x) =
      2*((sign b:ℝ)*x-refcut phase (cell i b).castSucc)/
        (refcut phase (cell i b).succ-refcut phase (cell i b).castSucc)-1 := by
  have h := rescale i b x (L (cell i b).castSucc) (L (cell i b).succ) (sign b)
  rw [phase_cut,phase_cut] at h
  apply h.trans
  have hp : refcut phase (cell i b).castSucc < refcut phase (cell i b).succ :=
    sub_pos.mp ((by norm_num : (0:ℝ) < 6.58).trans (nominal_width (small_argument (by norm_num)) _))
  field_simp [(sub_pos.mpr hp).ne']
  ring
end Rebase
end Wits.Gaussian.V14.InlineTransfer
end
end

/-! ### V14InlineTransferZZTest0 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Rebase
set_option maxHeartbeats 25000000 in
theorem row0 : ∀ b, validate 0 b = true := by
  intro b
  cases b
  · exact first_map
  decide +kernel
end Rebase
end Wits.Gaussian.V14.InlineTransfer
end
end

/-! ### V14InlineTransferZZTest1 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Rebase
set_option maxHeartbeats 25000000 in
theorem row1 : ∀ b, validate 1 b = true := by
  intro b
  cases b
  · decide +kernel
  decide +kernel
end Rebase
end Wits.Gaussian.V14.InlineTransfer
end
end

/-! ### V14InlineTransferZZTest2 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Rebase
set_option maxHeartbeats 25000000 in
theorem row2 : ∀ b, validate 2 b = true := by
  intro b
  cases b
  · decide +kernel
  decide +kernel
end Rebase
end Wits.Gaussian.V14.InlineTransfer
end
end

/-! ### V14InlineTransferZZTest3 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Rebase
set_option maxHeartbeats 25000000 in
theorem row3 : ∀ b, validate 3 b = true := by
  intro b
  cases b
  · decide +kernel
  decide +kernel
end Rebase
end Wits.Gaussian.V14.InlineTransfer
end
end

/-! ### V14InlineTransferZZTest4 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Rebase
set_option maxHeartbeats 25000000 in
theorem row4 : ∀ b, validate 4 b = true := by
  intro b
  cases b
  · decide +kernel
  decide +kernel
end Rebase
end Wits.Gaussian.V14.InlineTransfer
end
end

/-! ### V14InlineTransferZZTest5 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Rebase
set_option maxHeartbeats 25000000 in
theorem row5 : ∀ b, validate 5 b = true := by
  intro b
  cases b
  · decide +kernel
  decide +kernel
end Rebase
end Wits.Gaussian.V14.InlineTransfer
end
end

/-! ### V14InlineTransferZZTest6 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Rebase
set_option maxHeartbeats 25000000 in
theorem row6 : ∀ b, validate 6 b = true := by
  intro b
  cases b
  · decide +kernel
  decide +kernel
end Rebase
end Wits.Gaussian.V14.InlineTransfer
end
end
