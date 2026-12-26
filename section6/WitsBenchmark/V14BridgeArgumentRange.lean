/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeSeriesDrift
public import WitsBenchmark.V14BridgeLiftDensity

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open ClassicalBounds ClassicalBounds.Strips Central Reference
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
variable {θ : ℝ} {v : Fin 14 → ℝ} {T : ℝ → ℝ} {l : ℝ → Fin 13} {x W : ℝ}

theorem inner_rank : ∀ j : Fin 14, j ≠ 0 → j ≠ 13 → ∃ k, j = rank k := by
  decide +kernel

theorem local_range (hθ : |θ-pinned| ≤ 9.685e-10)
    (hs : Fine.size (Vcost θ v) W ≤ 2.344e-12) (hl : labelsOk θ v l) (hx : x ∈ mid) :
    |localZ θ (l x) x| ≤ 1.00061 := by
  let i := l x
  have hθ' := hθ.trans (by norm_num : (9.685e-10:ℝ) ≤ 1.02e-9)
  have hv (j : Fin 14) (h₀ : j ≠ 0) (h₁ : j ≠ 13) : |v j| ≤ 0.002 := by
    obtain ⟨k,rfl⟩ := inner_rank j h₀ h₁
    apply (velocity hθ' hs k).trans
    have cap (j : Fin 6) : (inputCap j:ℝ)/10^14 ≤ 0.002 := by
      fin_cases j <;> norm_num [inputCap,Matrix.cons_val]
    exact cap _
  have h : x ∈ Icc (phaseCut θ i.castSucc + v i.castSucc)
      (phaseCut θ i.succ + v i.succ) := hl x hx
  have hD : |x| ≤ 49.4 := le_of_not_gt hx
  have hL : phaseCut θ i.castSucc - 0.002 ≤ x := by
    by_cases h0 : i.castSucc = 0
    · rw [h0]
      have he : phaseCut pinned 0 = -49.4 := by
        rw [switch_zero,cutRef,show cutZ 0 = -39520000000000000000000 by decide +kernel]
        norm_num [arcScale]
      linarith only [(abs_le.mp (cut_speed hθ 0)).2,he,(abs_le.mp hD).1]
    have hb : i.castSucc ≠ 13 := by intro hh;have h' := congrArg Fin.val hh; simp at h';omega
    linarith only [h.1,(abs_le.mp (hv _ h0 hb)).1]
  have hR : x ≤ phaseCut θ i.succ + 0.002 := by
    by_cases h0 : i.succ = 13
    · rw [h0]
      have he : phaseCut pinned 13 = 49.4 := by
        rw [switch_zero,cutRef,show cutZ 13 = 39520000000000000000000 by decide +kernel]
        norm_num [arcScale]
      linarith only [(abs_le.mp (cut_speed hθ 13)).1,he,(abs_le.mp hD).2]
    have hb : i.succ ≠ 0 := Fin.succ_ne_zero i
    linarith only [h.2,(abs_le.mp (hv _ hb h0)).2]
  have hp := phase_width hθ i
  have hp' : 0 < phaseLength θ i := lt_of_lt_of_le (by norm_num : (0:ℝ) < 6.57) hp
  change |localZ θ i x| ≤ _
  rw [localZ,abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hp']
    linarith only [hL,hp]
  rw [sub_le_iff_le_add,div_le_iff₀ hp']
  unfold phaseLength at hp ⊢
  linarith only [hR,hp]

end Wits.Gaussian.V14.Inward.Arc
