/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseOffset

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

def step7 (a : ℤ × ℤ) := (prod430 a.1 a.2, prod430 a.2 attenuation)

def walk7 (u : ℤ) (r : Bool) : ℕ → ℤ × ℤ
  | 0 => (start7 (gap7 u r),ratio7 (gap7 u r))
  | n+1 => step7 (walk7 u r n)

def mesh7 (u k : ℤ) : ℤ :=
  if distance135 u k < 3105 then
    (walk7 u (decide (left135 u < k)) (distance135 u k)).1
  else 0

theorem walk7_eq (u : ℤ) (r : Bool) (n : ℕ) :
    walk7 u r n = (ray430 (offset7 u r) n,ratio430 (offset7 u r) n) := by
  induction n with
  | zero => rw [walk7,ray430,start7_eq,ratio7_eq]
  | succ n ih => rw [walk7,ih,step7,ray430,ratio430,attenuation_eq]

theorem mesh7_eq (u k : ℤ) : mesh430 u k = mesh7 u k := by
  rw [mesh430,offset_eq,mesh7,walk7_eq]

def index7At (u : ℤ) (r : Bool) (j : ℕ) : ℤ :=
  if r then left135 u + 1 + j else left135 u - j

theorem distance_at (u : ℤ) (r : Bool) (j : ℕ) :
    distance135 u (index7At u r j) = j ∧
    decide (left135 u < index7At u r j) = r := by
  cases r <;> simp only [index7At, Bool.false_eq_true, if_false, if_true, distance135]
  all_goals
    split <;> simp <;> omega

theorem index_at (u k : ℤ) :
    index7At u (decide (left135 u < k)) (distance135 u k) = k := by
  rw [index7At,distance135]
  split <;> split <;> simp_all <;> omega

theorem mesh_at (u : ℤ) (r : Bool) {j : ℕ} (hj : j < 3105) :
    mesh430 u (index7At u r j) = (walk7 u r j).1 := by
  rw [mesh7_eq,mesh7,(distance_at u r j).1,(distance_at u r j).2,if_pos hj]

end Wits.Gaussian.V14.Phase
