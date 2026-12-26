/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathACTrunc_M
public import WitsBenchmark.V14BridgeWideData

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Wide
open V13.FixedPath
set_option maxRecDepth 24000
set_option maxHeartbeats 4800000
def rW (j : Fin 29) : ℝ := (meshW j:ℝ)/10^6
def bW (i j : Fin 29) : ℝ := (matW i j:ℝ)/10^50
def yW (j : Fin 29) : ℝ := (valuesW j:ℝ)/10^36
def sol (q : Fin 29 → ℝ) (i : Fin 29) := ∑ j, bW i j*q j

theorem rBound (j : Fin 29) : |rW j| ≤ 1 := by
  have h : |(meshW j:ℝ)| ≤ 10^6 := by exact_mod_cast nodes_OK j
  rw [rW,abs_div,abs_of_pos (by norm_num : (0:ℝ)<10^6),div_le_iff₀ (by positivity),one_mul]
  exact h

theorem bBound (i j : Fin 29) : |bW i j| ≤ 320000000 := by
  have h : |(matW i j:ℝ)| ≤ 320000000*10^50 := by exact_mod_cast matrices_OK i j
  rw [bW,abs_div,abs_of_pos (by norm_num : (0:ℝ)<10^50),div_le_iff₀ (by positivity)]
  exact h


theorem fit (i : Fin 29) : |sol yW i - slope i| ≤ 1e-15 := by
  have h : |(∑ j, (matW i j:ℝ)*(valuesW j:ℝ)) -
    (if i=1 then (55316:ℝ)*10^71 else 0)| ≤ 10^71 := by exact_mod_cast values_OK i
  simp only [sol,bW,yW,div_mul_div_comm,←Finset.sum_div,slope]
  rw [div_sub' (by positivity),abs_div,abs_of_pos (by positivity :
    (0:ℝ)<10^50*10^36),div_le_iff₀ (by positivity)]
  convert h using 1
  · split <;> ring_nf
  · norm_num


/-- The remaining numerical input. These are samples of a specified real
    function. The integer checks on the proposed table do not imply this. -/
def SampleCheck : Prop :=
  ∀ j, |truncForce (pinned+0.00026*rW j) - yW j| ≤ 1e-24


end Wits.Gaussian.V14.Inward.Reach.Joint.Wide
