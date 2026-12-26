/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E19Actual_T

@[expose] public section

/-! The speed box of the local family at the actual cuts: the alignment `Changed` (0.004 at the middle cuts), carried
from the wide to the local reference cuts by `change_family` (0.0007). -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference Outer.Debit Outer.Rows.Thirteen
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option autoImplicit false
variable {θ : ℝ} {c : Fin 14 → ℝ}

theorem local_long (hθ : |θ-phase| ≤ 0.00026) (hm : Moved c (Outer.Debit.refcut θ))
    (hc : Fill.Align.Changed (template θ c) θ) : Moving.Long (Outer.Debit.diffcut c θ) := by
  have key : ∀ i, displacement (free i) ≤ (Moving.Layer.longSpeed i:ℤ) ∨
      ∃ j, free i = Fill.Align.wideCut j ∧ j ≠ 0 ∧ j ≠ 7 ∧ 5 ≤ Moving.Layer.longSpeed i ∧
        free i ≠ 1 ∧ free i ≠ 12 := by decide +kernel
  intro i
  rcases key i with he|⟨j,he,hl,hu,hj,h₁,h₂⟩
  · have hv : (displacement (free i):ℝ) ≤ (Moving.Layer.longSpeed i:ℝ) := by exact_mod_cast he
    exact (hm.2.2 (free i)).trans (div_le_div_of_nonneg_right hv (by norm_num))
  have hv : 5 ≤ (Moving.Layer.longSpeed i:ℝ) := by exact_mod_cast hj
  have hx := hc.central (hθ.trans (by norm_num)) j
  rw [Fill.Align.fee,if_neg (not_or.mpr ⟨hl,hu⟩),←he,←template_shared θ c _ h₁ h₂] at hx
  have hd := (Outer.Debit.Align.change_family hθ (free i) 0).1
  rw [abs_sub_comm] at hd
  have hh := (abs_sub_le (c (free i)) (Outer.Wide13.location (free i) (Outer.Wide13.argument θ))
    (Outer.Local13.location (free i) (Outer.Local13.argument θ))).trans_lt (add_lt_add hx hd)
  change |c (free i)-Outer.Local13.location (free i) (Outer.Local13.argument θ)| ≤ _
  exact hh.le.trans (by linarith only [hv])

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
end
