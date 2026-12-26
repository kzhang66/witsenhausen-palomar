/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathYSpectrum

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
set_option Elab.async false

abbrev IMat := Fin 11 → Fin 11 → ℤ
abbrev RM := Fin 11 → Fin 11 → ℝ
def get11 (d : Fin 11 → List ℤ) (i j : Fin 11) := atIndex (d i) j.val
def boundN (i j : Fin 11) := max (get11 outerN i j) (get11 outerN j i)
def boundZ : IMat := get11 outerZ
def valueMat (A : IMat) (i j : Fin 11) := (A i j:ℝ)/matrixUnit
def rightCheck (A : IMat) (b : Fin 11 → ℤ) (i : Fin 11) := ∑ j, A i j*b j

theorem signs_checked : ∀ i j : Fin 11, 0 ≤ boundN i j ∧ boundZ i j = boundZ j i ∧
    (i ≠ j → boundZ i j ≤ 0) := by decide +kernel

theorem rows_checked : ∀ i : Fin 11, 0 < rightD i ∧ 0 < rightW i ∧
    10^9*rightCheck boundN rightD i < 428919*(matrixUnit:ℤ)*rightD i ∧
    535761*(matrixUnit:ℤ)*rightW i < 10^7*rightCheck boundZ rightW i := by decide +kernel

theorem comparisons_checked : ∀ i j : Fin 11,
    2*boundZ i j ≤ get11 crossLo i j + get11 crossLo j i ∧
    (i ≠ j → get11 crossHi i j + get11 crossHi j i ≤ -(2*boundZ i j)) ∧
    get11 crossLo i j ≤ get11 crossHi i j := by decide +kernel

theorem matrix_unit_pos : (0:ℝ) < matrixUnit := by norm_num [matrixUnit]

end Wits.Gaussian.V13.FixedPath
