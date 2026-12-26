/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgePhaseData_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer Central
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}

def sameCuts (x y : ℝ) := ∀ i : Fin 6, x < cut i ↔ y < cut i

theorem branch_pair (hx : x ∈ Icc (0:ℝ) 49.4) (hy : y ∈ Icc (0:ℝ) 49.4)
    (h : sameCuts x y) :
    |choose tail pieces x| ≤ 46 ∧ |choose tail pieces x - choose tail pieces y| ≤ 0.04*|x-y| := by
  have finish (c : Piece) (hs : safePiece c) (h₁ : x ∈ Icc c.1 c.2.1)
      (h₂ : y ∈ Icc c.1 c.2.1) :
      |branch c x| ≤ 46 ∧ |branch c x - branch c y| ≤ 0.04*|x-y| :=
    ⟨(cheb_abs _ _ _).trans hs.2.1,branch_change hs h₁ h₂⟩
  have ax₀ : pc0.1 ≤ x := by rw [show pc0.1 = 0 by norm_num [pc0]]; exact hx.1
  have ay₀ : pc0.1 ≤ y := by rw [show pc0.1 = 0 by norm_num [pc0]]; exact hy.1
  simp only [pieces,choose]
  have e0 : x < pc0.2.1 ↔ y < pc0.2.1 := h 0
  by_cases h0 : x < pc0.2.1
  · rw [if_pos h0,if_pos (e0.mp h0)]
    exact finish _ safe0 ⟨ax₀,h0.le⟩ ⟨ay₀,(e0.mp h0).le⟩
  rw [if_neg h0,if_neg (mt e0.mpr h0)]
  have ax₁ : pc1.1 ≤ x := le_of_not_gt h0
  have ay₁ : pc1.1 ≤ y := le_of_not_gt (mt e0.mpr h0)
  have e1 : x < pc1.2.1 ↔ y < pc1.2.1 := h 1
  by_cases h1 : x < pc1.2.1
  · rw [if_pos h1,if_pos (e1.mp h1)]
    exact finish _ safe1 ⟨ax₁,h1.le⟩ ⟨ay₁,(e1.mp h1).le⟩
  rw [if_neg h1,if_neg (mt e1.mpr h1)]
  have ax₂ : pc2.1 ≤ x := le_of_not_gt h1
  have ay₂ : pc2.1 ≤ y := le_of_not_gt (mt e1.mpr h1)
  have e2 : x < pc2.2.1 ↔ y < pc2.2.1 := h 2
  by_cases h2 : x < pc2.2.1
  · rw [if_pos h2,if_pos (e2.mp h2)]
    exact finish _ safe2 ⟨ax₂,h2.le⟩ ⟨ay₂,(e2.mp h2).le⟩
  rw [if_neg h2,if_neg (mt e2.mpr h2)]
  have ax₃ : pc3.1 ≤ x := le_of_not_gt h2
  have ay₃ : pc3.1 ≤ y := le_of_not_gt (mt e2.mpr h2)
  have e3 : x < pc3.2.1 ↔ y < pc3.2.1 := h 3
  by_cases h3 : x < pc3.2.1
  · rw [if_pos h3,if_pos (e3.mp h3)]
    exact finish _ safe3 ⟨ax₃,h3.le⟩ ⟨ay₃,(e3.mp h3).le⟩
  rw [if_neg h3,if_neg (mt e3.mpr h3)]
  have ax₄ : pc4.1 ≤ x := le_of_not_gt h3
  have ay₄ : pc4.1 ≤ y := le_of_not_gt (mt e3.mpr h3)
  have e4 : x < pc4.2.1 ↔ y < pc4.2.1 := h 4
  by_cases h4 : x < pc4.2.1
  · rw [if_pos h4,if_pos (e4.mp h4)]
    exact finish _ safe4 ⟨ax₄,h4.le⟩ ⟨ay₄,(e4.mp h4).le⟩
  rw [if_neg h4,if_neg (mt e4.mpr h4)]
  have ax₅ : pc5.1 ≤ x := le_of_not_gt h4
  have ay₅ : pc5.1 ≤ y := le_of_not_gt (mt e4.mpr h4)
  have e5 : x < pc5.2.1 ↔ y < pc5.2.1 := h 5
  by_cases h5 : x < pc5.2.1
  · rw [if_pos h5,if_pos (e5.mp h5)]
    exact finish _ safe5 ⟨ax₅,h5.le⟩ ⟨ay₅,(e5.mp h5).le⟩
  rw [if_neg h5,if_neg (mt e5.mpr h5)]
  have ax₆ : pc6.1 ≤ x := le_of_not_gt h5
  have ay₆ : pc6.1 ≤ y := le_of_not_gt (mt e5.mpr h5)
  have hg : 49.4 < pc6.2.1 := by norm_num [pc6]
  rw [if_pos (hx.2.trans_lt hg),if_pos (hy.2.trans_lt hg)]
  exact finish _ safe6 ⟨ax₆,hx.2.trans hg.le⟩ ⟨ay₆,hy.2.trans hg.le⟩

theorem reference_inside (hx : x ∈ mid) : |I94 x| ≤ 46 := by
  have hh : |x| ≤ 49.4 := le_of_not_gt hx
  have H : |choose tail pieces (|x|)| ≤ 46 :=
    (branch_pair ⟨abs_nonneg _,hh⟩ ⟨abs_nonneg _,hh⟩ (fun _ => Iff.rfl)).1
  unfold I94 Reference.odd
  split
  · norm_num
  split
  next h => rwa [abs_of_pos h] at H
  next h => rw [abs_neg]; rwa [abs_of_nonpos (le_of_not_gt h)] at H

theorem reference_change (hx : x ∈ mid) (hy : y ∈ mid)
    (hb : x = y ∨ (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0))
    (h : sameCuts |x| |y|) : |I94 x - I94 y| ≤ 0.04*|x-y| := by
  have H := (branch_pair ⟨abs_nonneg x,le_of_not_gt hx⟩
    ⟨abs_nonneg y,le_of_not_gt hy⟩ h).2
  rcases hb with hxy|⟨u,v⟩|⟨u,v⟩
  · simp [hxy]
  · rw [abs_of_pos u,abs_of_pos v] at H
    simpa only [I94,Reference.odd,if_neg u.ne',if_neg v.ne',if_pos u,if_pos v] using H
  · rw [abs_of_neg u,abs_of_neg v,neg_sub_neg,abs_sub_comm y x] at H
    simp only [I94,Reference.odd,if_neg u.ne,if_neg v.ne,if_neg (not_lt.mpr u.le),if_neg (not_lt.mpr v.le),
      neg_sub_neg,abs_sub_comm (choose tail pieces (-y))]
    exact H

end Wits.Gaussian.V14.ClassicalBounds
