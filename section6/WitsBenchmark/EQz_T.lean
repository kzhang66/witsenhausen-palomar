/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EQq
public import WitsBenchmark.EQv

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 50000
/-! Endpoint matrix, last part: the uniform cover and the links to the later proof. -/
open Set MeasureTheory
noncomputable section
namespace Wits.Gaussian.V14.Red.EP
open V13.FixedPath V11 V13.Flow Phase Phase.Ellipse Phase.Hessian Inward.Reach Inward.Reach.Joint Reference
variable {θ : ℝ} {v w : Fin 14 → ℝ}
theorem matrix_unit : ((matrixUnit:ℕ):ℝ) = 2^112 := uM
theorem bounds_of {Z z0 r : ℕ} {x : ℝ} (h : |x-((Z:ℝ)-z0)| ≤ r) : bounds ⟨Z,z0+r,Z+r,z0⟩ x := by
  rw [abs_le] at h
  simp only [bounds,below,above]; push_cast
  constructor <;> linarith [h.1,h.2]
theorem raw_cover (ht : |θ-pinned| ≤ 0.000000035) (hw : ∀ i, |w i| ≤ 0.002) (ev : NodeBudget.Inputs θ v w) (ew : NodeBudget.Inputs θ w w) : RawCover θ v w pc := by
  constructor
  · intro i j l
    rw [matrix_unit]
    exact bounds_of (node_ok ew ev i j l)
  · intro k l
    rw [matrix_unit]
    exact bounds_of (seam_ok ew ht hw k l)
/-- replaces Numeric.cover for the certificate EndpointTests centered candidate -/
theorem columns (b : Box θ v) (av : NodeBudget.Admissible v) : ColumnTests θ v := by
  intro x hx a ha
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha.1,ha.2.trans hx.2⟩
  exact ⟨pc.padded,(raw_cover b.small (along_small b.smallV ha') (NodeBudget.path_inputs b av hx ha') (NodeBudget.path_inputs b av ha' ha')).pad,ledger⟩
theorem nodes (b : Box θ v) (av : NodeBudget.Admissible v) : allInclusions θ v :=
  inclusions_of_columns b.small b.smallV b.pin (columns b av)
/-- takes the place of AllRows.complete_numeric.earlier -/
theorem earlier {T : ℝ → ℝ} {d : Fin 14 → ℝ} {u : Bool → ℝ} (ht : T ∈ classical.canonical) (e : Inward.Reach.Joint.Earlier T θ d u) :
    allInclusions θ (moves θ d) := by
  obtain ⟨b,r⟩ := NodeBudget.input_of_earlier e ht
  exact nodes b r
open Inward.Jumps in
/-- takes the place of AllRows.prior_from_rows -/
theorem prior_from_rows (h : PriorGeometryAndRows) : PriorCover := by
  intro S hs
  obtain ⟨T,ht,he,θ,c,u,a,m,f,g⟩ := h S hs
  exact ⟨T,ht,he,θ,c,u,a,m,earlier ht a,f,g⟩
end Wits.Gaussian.V14.Red.EP

