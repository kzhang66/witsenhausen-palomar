/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseEnergy

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ x u : ℝ} {v w : Fin 14 → ℝ} {i : Fin 13}

def errorPad : ℝ := 1/10^9

theorem errorPad_le : errorPad ≤ (1:ℝ)/10^7 := by norm_num [errorPad]

def rawG (θ : ℝ) (w : Fin 14 → ℝ) (i : Fin 13) (k : Fin 11) (u : ℝ) :=
  0.04*unitLift i k - observe (meshTest θ w u i k true)

def rawB (θ : ℝ) (w : Fin 14 → ℝ) (i : Fin 13) (k : Fin 11) (x u : ℝ) :=
  0.04*(u-x)*unitLift i k - observe (meshTest θ w u i k false)

def rawSlope (θ : ℝ) (w : Fin 14 → ℝ) (x u : ℝ) :=
  0.04*(u-x) + observe (rowPart true (meshFitted θ w) u)

def rawNodes (θ : ℝ) (v w : Fin 14 → ℝ) (i : Fin 13) (j : Fin 48) (k : Fin 11) :=
  rawG θ w i k (raised θ w i (moveX θ v i j))

def rawUpper (θ : ℝ) (v w : Fin 14 → ℝ) (i : Fin 13) (j : Fin 48) (k : Fin 11) :=
  |rawNodes θ v w i j k| + errorPad

theorem grid_padding (ht : |θ-pinned| ≤ 0.000000035) (hw : ∀ j, |w j| ≤ 0.002)
    (hu : |u| ≤ 45) (i : Fin 13) (k : Fin 11) (x : ℝ) :
    |gColumn θ w i k u-rawG θ w i k u| ≤ errorPad ∧
    |bColumn θ w i k x u-rawB θ w i k x u| ≤ errorPad ∧
    |rowSlope 0.04 (fitted θ w) x u-rawSlope θ w x u| ≤ errorPad := by
  have h₁ := (complete_column ht hw hu i k true).2
  have h₂ := (complete_column ht hw hu i k false).2
  have h₃ := (complete_endpoint ht hw hu).2
  have h₀ : (1:ℝ)/10^9 ≤ errorPad := by norm_num [errorPad]
  refine ⟨?_,?_,?_⟩
  · rw [gColumn,realG,rawG,sub_sub_sub_cancel_left]
    exact h₁.le.trans h₀
  · rw [bColumn,rawB,sub_sub_sub_cancel_left]
    exact h₂.le.trans h₀
  change |row0 true (fitted θ w) x u - _| ≤ _
  rw [real_row,if_pos rfl,rawSlope,add_sub_add_left_eq_sub,abs_sub_comm]
  exact h₃.le.trans h₀

theorem raw_node_padding (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hw : ∀ j, |w j| ≤ 0.002) (i : Fin 13) (j : Fin 48) (k : Fin 11) :
    |exactNodes θ v w i j k-rawNodes θ v w i j k| ≤ errorPad := by
  have hu : |raised θ w i (moveX θ v i j)| ≤ 45 := by
    rw [raised]
    exact (abs_add_le _ _).trans (by linarith only [lift_size hw i,
      (original_geometry ht (still_inside ht hv i j)).2.1.1])
  exact (grid_padding ht hw hu i k 0).1

theorem raw_node_upper (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hw : ∀ j, |w j| ≤ 0.002) (i : Fin 13) (j : Fin 48) (k : Fin 11) :
    |exactNodes θ v w i j k| ≤ rawUpper θ v w i j k := by
  unfold rawUpper
  linarith only [abs_sub_abs_le_abs_sub (exactNodes θ v w i j k) (rawNodes θ v w i j k),
    raw_node_padding ht hv hw i j k]

theorem endpoint_padding (ht : |θ-pinned| ≤ 0.000000035) (hw : ∀ j, |w j| ≤ 0.002)
    (he : edgeOf θ w i x) (k : Fin 11) :
    let t := raised θ w i x
    |bColumn θ w i k x t-rawB θ w i k x t| ≤ errorPad ∧
    |rowSlope 0.04 (fitted θ w) x t-rawSlope θ w x t| ≤ errorPad ∧
    |deriv (realSignal θ i) x| ≤ 0.065 := by
  have hx := (edge_node ht hw he).1
  have hu := (displaced_geometry ht hw hx).2.1.le.trans (by norm_num : (44.99:ℝ) ≤ 45)
  have hh := (grid_padding ht hw hu i k x).2
  exact ⟨hh.1,hh.2,(extension_slope ht hw hx).le⟩

end Ellipse

end Wits.Gaussian.V14.Phase
