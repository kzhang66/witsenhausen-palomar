/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RaySurplus_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Jet
def A (n : ℕ) := 537000+1000*n
def Lz (j : ℕ) := 470000+100*(j*4)
def Rz (j : ℕ) := 470000+100*(j*4+4)
def income (n j : ℕ) := gain (A n) (A (n+1)) (Lz j) (Rz j)
def outgo (n j : ℕ) := loss (A n) (A (n+1)) (Lz j) (Rz j)
def strip (n : ℕ) := decide (fold (outgo n) 150 ≤ fold (income n) 150)
theorem strip0 : strip 0 = true := by decide +kernel
theorem strip1 : strip 1 = true := by decide +kernel
theorem strip2 : strip 2 = true := by decide +kernel
theorem strip3 : strip 3 = true := by decide +kernel
theorem strip4 : strip 4 = true := by decide +kernel
theorem strip5 : strip 5 = true := by decide +kernel
theorem strip6 : strip 6 = true := by decide +kernel
theorem strip7 : strip 7 = true := by decide +kernel
theorem strip8 : strip 8 = true := by decide +kernel
theorem strip9 : strip 9 = true := by decide +kernel
theorem strip10 : strip 10 = true := by decide +kernel
theorem strip11 : strip 11 = true := by decide +kernel
theorem strip12 : strip 12 = true := by decide +kernel
theorem strip13 : strip 13 = true := by decide +kernel
theorem strip14 : strip 14 = true := by decide +kernel
theorem strips : ∀ n, n < 15 → strip n = true
  | 0, _ => strip0
  | 1, _ => strip1
  | 2, _ => strip2
  | 3, _ => strip3
  | 4, _ => strip4
  | 5, _ => strip5
  | 6, _ => strip6
  | 7, _ => strip7
  | 8, _ => strip8
  | 9, _ => strip9
  | 10, _ => strip10
  | 11, _ => strip11
  | 12, _ => strip12
  | 13, _ => strip13
  | 14, _ => strip14
  | n+15, _ => by omega
end Jet
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
