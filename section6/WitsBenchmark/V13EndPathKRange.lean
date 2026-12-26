/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKCenters

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

def localZ (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  2*(x-phaseCut θ i.castSucc)/phaseLength θ i-1

theorem width_center (i : Fin 13) :
    6.581 ≤ cutRef i.succ-cutRef i.castSucc ∧ cutRef i.succ-cutRef i.castSucc ≤ 9.039 := by
  have hl : 6581*(arcScale:ℝ) ≤ ((cutZ i.succ:ℝ)-cutZ i.castSucc)*1000 := by
    exact_mod_cast (width_file i).1
  have hu : ((cutZ i.succ:ℝ)-cutZ i.castSucc)*1000 ≤ 9039*(arcScale:ℝ) := by
    exact_mod_cast (width_file i).2
  rw [cutRef,cutRef,←sub_div,le_div_iff₀ arith_scale,div_le_iff₀ arith_scale]
  constructor <;> linarith

theorem lengths (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) :
    6.58 < phaseLength θ i ∧ phaseLength θ i < 9.04 := by
  obtain ⟨h₀,h₁⟩ := width_center i
  obtain ⟨h₂,h₃⟩ := abs_le.mp (cut_drift ht i.castSucc)
  obtain ⟨h₄,h₅⟩ := abs_le.mp (cut_drift ht i.succ)
  unfold phaseLength;constructor <;> linarith

theorem proper_interval (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ i, |v i| ≤ 0.002)
    (i : Fin 13) : displaced θ v i.castSucc < displaced θ v i.succ := by
  have h := (lengths ht i).1
  unfold phaseLength at h
  unfold displaced
  linarith [(abs_le.mp (hv i.castSucc)).2,(abs_le.mp (hv i.succ)).1]

theorem extension_size (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ i, |v i| ≤ 0.002)
    (hx : x ∈ Icc (displaced θ v i.castSucc) (displaced θ v i.succ)) :
    |localZ θ i x| ≤ 1.00061 := by
  have h := (lengths ht i).1
  have hp : 0 < phaseLength θ i := by linarith
  rw [localZ,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hp,div_le_iff₀ hp]
  unfold phaseLength at h ⊢
  obtain ⟨hl,hr⟩ := hx
  unfold displaced at hl hr
  constructor <;> linarith [(abs_le.mp (hv i.castSucc)).1,(abs_le.mp (hv i.succ)).2]

end Wits.Gaussian.V13.FixedPath
