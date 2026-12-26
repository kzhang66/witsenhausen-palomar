/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeBranchBudget
public import WitsBenchmark.V14BridgeArgumentRange
public import WitsBenchmark.V14BridgeSignedLabels
public import WitsBenchmark.V14BridgeStaticPrice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open ClassicalBounds ClassicalBounds.Strips Central Reference
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
variable {θ : ℝ} {v : Fin 14 → ℝ} {T : ℝ → ℝ} {l : ℝ → Fin 13} {x W : ℝ}

namespace Ledger
theorem physical_at_pin (i : Fin 13) (hz : x ≠ 0) (hc : signedCell i x) :
    |I94 x-realSignal pinned i x| ≤ (if outside i then 7e-8 else 3e-13) ∧
    (outside i → x ∈ remote) := by
  obtain ⟨s,j,rfl,hsg,hj⟩ := hc
  have eq : I94 x = (sign s:ℝ)*branch (sourcePiece j) (|x|) := by
    rw [←chosen j hj,I94,Reference.odd,if_neg hz]
    cases s
    · simp [sign] at hsg ⊢
      have hn : x < 0 := by linarith only [abs_pos.mpr hz,hsg]
      rw [if_neg (not_lt.mpr hn.le),abs_of_neg hn]
    · simp [sign] at hsg ⊢
      rw [if_pos (lt_of_le_of_ne hsg hz.symm),abs_of_nonneg hsg]
  have he : outside (serial s j) ↔ j.val=6 := by
    unfold outside serial
    cases s <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega
  constructor
  · rw [eq,abs_sub_comm,if_congr he rfl rfl]
    apply (fine_branch s j hsg (Ioo_subset_Icc_self hj)).trans
    unfold fineTicks
    split_ifs <;> norm_num
  · intro h
    have heq : j = 6 := Fin.ext (he.mp h)
    subst j
    exact lt_trans (show 40.36 < pc6.1 by norm_num [pc6]) hj.1

theorem budget_at_pin (i : Fin 13) (hz : x ≠ 0) (hc : signedCell i x) :
    |I94 x-realSignal pinned i x| ≤ 3e-13 + farCharge x := by
  obtain ⟨hb,he⟩ := physical_at_pin i hz hc
  by_cases h : outside i
  · rw [if_pos h] at hb
    rw [farCharge,indicator_of_mem (he h)]
    linarith only [hb]
  rw [if_neg h] at hb
  exact hb.trans (le_add_of_nonneg_right (indicator_nonneg (fun _ _ => by norm_num) x))

end Ledger

/-- The previous polynomial-comparison input is now a conclusion. The
    estimates use the pinned polynomial and the small phase variation. -/
theorem physical_match (hθ : |θ-pinned| ≤ 9.685e-10)
    (hs : Fine.size (Vcost θ v) W ≤ 2.344e-12) (hl : labelsOk θ v l) :
    polyCheck θ v l := by
  have hd := narrow_for_phase (hθ.trans (by norm_num : (9.685e-10:ℝ) ≤ 1.02e-9)) hs
  filter_upwards [Ledger.signed_ae hd hl] with x hx
  intro hm
  obtain ⟨hz,hc⟩ := hx hm
  have h₁ := Ledger.budget_at_pin _ hz hc
  have h₂ := drift hθ (l x) (local_range hθ hs hl hm.1)
  rw [abs_sub_comm] at h₂
  apply (abs_sub_le _ (realSignal pinned (l x) x) _).trans
  apply (add_le_add h₁ h₂).trans
  split_ifs <;> linarith

/-- The action part needs only a measurable description of the displaced
    cells and the two small scalars. There is no local range, risk, lift,
    polynomial accuracy or signal-error bound assumed here. -/
theorem actions_of_geometry (ht : T ∈ classical.canonical) (hl : labelsOk θ v l)
    (hm : Measurable l) (hθ : |θ-pinned| < 9.685e-10)
    (hs : Fine.size (Vcost θ v) (Wcost T θ v l) ≤ 2.344e-12) :
    narrow (offset θ v) ∧ clean T (offset θ v) ∧ conclusion T :=
  reduced_actions ht hl hm (physical_match hθ.le hs hl) hθ hs

end Wits.Gaussian.V14.Inward.Arc
