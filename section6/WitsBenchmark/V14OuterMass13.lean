/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterInput13
public import WitsBenchmark.V14OuterAreaBounds

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13 V13.Flow
namespace Rows.Thirteen

def areaLow : Cut → ℤ := ![-6266570686577501256039096, -6266570686577499724368253, -6266570686053698994325920, -6266564494777137657768733, -6262843680032756646803905, -6013624127674341154897492, -3296270393780802689386682, 2969848027952841742161438, 5933733516530001110007955, 6260848315617004980081100, 6266559369001640383834389, 6266570684638700589292279, 6266570686577489755362297, 6266570686577501256039093]
def areaHigh : Cut → ℤ := ![-6266570686577501256039093, -6266570686577489755362297, -6266570684638700589292279, -6266559369001640383834389, -6260848315617004980081100, -5933733516530001110007955, -2837665276720739458739506, 3171040392705697669653760, 6013624127674341154897492, 6262843680032756646803905, 6266564494777137657768733, 6266570686053698994325920, 6266570686577499724368253, 6266570686577501256039096]

theorem low_checked : ∀ i, areaCheck (bottom i) (areaLow i) (areaLow i+3) := by decide +kernel
theorem high_checked : ∀ i, areaCheck (top i) (areaHigh i-3) (areaHigh i) := by decide +kernel

theorem bounds : ∀ i : Cell, 0 < lower i ∧
    (lower i:ℤ) = areaLow i.succ - areaHigh i.castSucc ∧
    (upper i:ℤ) = areaHigh i.succ - areaLow i.castSucc := by decide +kernel

def Cuts (c : Cut → ℝ) := ∀ i, coord (bottom i) ≤ c i ∧ c i ≤ coord (top i)

theorem fills {c : Cut → ℝ} (h : Cuts c) (i : Cut) :
    (areaLow i:ℝ) ≤ scaled (c i) ∧ scaled (c i) ≤ areaHigh i :=
  chord (h i).1 (h i).2 (low_checked i) (high_checked i)

theorem sizes {c : Cut → ℝ} (h : Cuts c) (i : Cell) :
    (lower i:ℝ) ≤ scaled (c i.succ) - scaled (c i.castSucc) ∧
    scaled (c i.succ) - scaled (c i.castSucc) ≤ (upper i:ℝ) := by
  have hl := congrArg (Int.cast (R:=ℝ)) (bounds i).2.1
  have hu := congrArg (Int.cast (R:=ℝ)) (bounds i).2.2
  push_cast at hl hu
  rw [hl,hu]
  exact ⟨sub_le_sub (fills h _).1 (fills h _).2,sub_le_sub (fills h _).2 (fills h _).1⟩

end Rows.Thirteen

end Wits.Gaussian.V14.Outer
