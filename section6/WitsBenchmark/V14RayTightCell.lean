/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RaySurplus_M
public import WitsBenchmark.V14RayStripSum

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Jet
open Finset

def Vx (n : ℕ) := 495000+10*n
def Oz (j : ℕ) := 470050+100*j
def baseLo (i : Bool) (j : ℕ) := (coefA i * 10^7) * smallQuick (dist (Oz j) (lowerLoc i))
def baseHi (i : Bool) (j : ℕ) := (coefA i * 10^7) * largeQuick (dist (Oz j) (lowerLoc i))
def cellLo (i : Bool) (m n j : ℕ) :=
  whole (smallQuick (dist (Oz j) (Vx n))) (baseLo i j) (raw (10*m))
def cellHi (i : Bool) (m n j : ℕ) :=
  ceil (largeQuick (dist (Oz j) (Vx n))) (baseHi i j) (raw (10*m))

theorem vx_eq (n : ℕ) : coord (Vx n) = node 49.5 n := by
  unfold coord Vx node
  push_cast
  ring

theorem oz_eq (j : ℕ) : coord (Oz j) = obs j := by
  unfold coord Oz obs mesh
  push_cast
  ring

theorem normal (j n : ℕ) :
    unit (smallQuick (dist (Oz j) n)) ≤ φ (coord n) (obs j) ∧
    φ (coord n) (obs j) ≤ unit (largeQuick (dist (Oz j) n)) := by
  rw [smallQuick_eq,largeQuick_eq,← oz_eq]
  exact ⟨move ..,le_large (dist_sq ..)⟩

theorem base (i : Bool) (j : ℕ) :
    unit (baseLo i j) ≤ 10^33 * density i (obs j) ∧
    10^33 * density i (obs j) ≤ unit (baseHi i j) := by
  have he := normal j (lowerLoc i)
  rw [coord_l] at he
  rw [baseLo,baseHi,u_mul,u_mul,Nat.cast_mul,coefA_eq,density]
  push_cast
  constructor
  · linarith only [mul_le_mul_of_nonneg_left he.1 (rates_ok i).1.le]
  linarith only [mul_le_mul_of_nonneg_left he.2 (rates_ok i).1.le]

def cash (i : Bool) (m n j : ℕ) :=
  h (density i (obs j)) (amount (10*m)) (obs j) (node 49.5 n)
theorem cell (i : Bool) (m n j : ℕ) :
    unit (cellLo i m n j) ≤ cash i m n j ∧ cash i m n j ≤ unit (cellHi i m n j) := by
  have ht := normal j (Vx n)
  rw [vx_eq] at ht
  have hp := base i j
  have hy := mul_pos (by norm_num : (0:ℝ) < 10^33) (pos i (obs j))
  rw [cash,←rate_scaled]
  exact ⟨whole_le (phi_pos ..) hy _ ht.1 hp.1,le_ceil (phi_pos ..) hy _ ht.2 hp.2⟩

theorem sum_cash (i : Bool) (m n : ℕ) :
    unit (fold (cellLo i m n) 600) ≤ ∑ j ∈ range 600, cash i m n j ∧
    ∑ j ∈ range 600, cash i m n j ≤ unit (fold (cellHi i m n) 600) := by
  rw [unit,unit,fold_eq,fold_eq,Nat.cast_sum,Nat.cast_sum,sum_div,sum_div]
  exact ⟨sum_le_sum (fun j _ => (cell i m n j).1),sum_le_sum (fun j _ => (cell i m n j).2)⟩
end Jet
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
