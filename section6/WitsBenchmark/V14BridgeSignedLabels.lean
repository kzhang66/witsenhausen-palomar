/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeStaticData
public import WitsBenchmark.V14BridgeLiftDensity

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open ClassicalBounds ClassicalBounds.Strips Central Reference
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
variable {θ : ℝ} {v : Fin 14 → ℝ} {T : ℝ → ℝ} {l : ℝ → Fin 13} {x W : ℝ}


namespace Ledger
variable {i₀ : Fin 13}

theorem source_nonneg (j : Fin 7) : 0 ≤ (sourcePiece j).1 := by
  fin_cases j <;> norm_num [sourcePiece,pc0,pc1,pc2,pc3,pc4,pc5,pc6,Matrix.cons_val]

theorem chosen {u : ℝ} (j : Fin 7) (hu : u ∈ Ioo (sourcePiece j).1 (sourcePiece j).2.1) :
    choose tail pieces u = branch (sourcePiece j) u := by
  have h1 : pc0.2.1 < pc1.2.1 := by norm_num [pc0,pc1]
  have h2 : pc1.2.1 < pc2.2.1 := by norm_num [pc1,pc2]
  have h3 : pc2.2.1 < pc3.2.1 := by norm_num [pc2,pc3]
  have h4 : pc3.2.1 < pc4.2.1 := by norm_num [pc3,pc4]
  have h5 : pc4.2.1 < pc5.2.1 := by norm_num [pc4,pc5]
  simp only [pieces,choose]
  fin_cases j
  · change u ∈ Ioo pc0.1 pc0.2.1 at hu
    rw [if_pos hu.2]
    rfl
  · change u ∈ Ioo pc1.1 pc1.2.1 at hu
    have a0 : pc0.2.1 < u := hu.1
    rw [if_neg (not_lt.mpr a0.le), if_pos hu.2]
    rfl
  · change u ∈ Ioo pc2.1 pc2.2.1 at hu
    have a1 : pc1.2.1 < u := hu.1
    have a0 := h1.trans a1
    rw [if_neg (not_lt.mpr a0.le),if_neg (not_lt.mpr a1.le), if_pos hu.2]
    rfl
  · change u ∈ Ioo pc3.1 pc3.2.1 at hu
    have a2 : pc2.2.1 < u := hu.1
    have a1 := h2.trans a2
    have a0 := h1.trans a1
    rw [if_neg (not_lt.mpr a0.le),if_neg (not_lt.mpr a1.le),if_neg (not_lt.mpr a2.le), if_pos hu.2]
    rfl
  · change u ∈ Ioo pc4.1 pc4.2.1 at hu
    have a3 : pc3.2.1 < u := hu.1
    have a2 := h3.trans a3
    have a1 := h2.trans a2
    have a0 := h1.trans a1
    rw [if_neg (not_lt.mpr a0.le),if_neg (not_lt.mpr a1.le),if_neg (not_lt.mpr a2.le),if_neg (not_lt.mpr a3.le), if_pos hu.2]
    rfl
  · change u ∈ Ioo pc5.1 pc5.2.1 at hu
    have a4 : pc4.2.1 < u := hu.1
    have a3 := h4.trans a4
    have a2 := h3.trans a3
    have a1 := h2.trans a2
    have a0 := h1.trans a1
    rw [if_neg (not_lt.mpr a0.le),if_neg (not_lt.mpr a1.le),if_neg (not_lt.mpr a2.le),if_neg (not_lt.mpr a3.le),if_neg (not_lt.mpr a4.le), if_pos hu.2]
    rfl
  · change u ∈ Ioo pc6.1 pc6.2.1 at hu
    have a5 : pc5.2.1 < u := hu.1
    have a4 := h5.trans a5
    have a3 := h4.trans a4
    have a2 := h3.trans a3
    have a1 := h2.trans a2
    have a0 := h1.trans a1
    rw [if_neg (not_lt.mpr a0.le),if_neg (not_lt.mpr a1.le),if_neg (not_lt.mpr a2.le),if_neg (not_lt.mpr a3.le),if_neg (not_lt.mpr a4.le),if_neg (not_lt.mpr a5.le), if_pos hu.2]
    rfl
def cleanLabel (i : Fin 13) (x : ℝ) :=
  (∀ k, rank k = i.castSucc → Strips.center k < x) ∧
  (∀ k, rank k = i.succ → x < Strips.center k)

theorem label_order (hd : narrow (offset θ v))
    (ha : x ∉ moved (align (offset θ v))) (hne : ∀ k, x ≠ Strips.center k)
    (hx : x ∈ Ioo (displaced θ v i₀.castSucc) (displaced θ v i₀.succ)) :
    cleanLabel i₀ x := by
  have hg (k : Fin 12) : x ∉ Ioo (min (Strips.center k) (displaced θ v (rank k)))
      (max (Strips.center k) (displaced θ v (rank k))) := by
    intro hk
    have hb : x ∈ band (offset θ v) k := by
      rw [band,offset,add_sub_cancel]
      exact hk
    have h : x = align (offset θ v) x := not_ne_iff.mp ha
    rw [translate hd hb] at h
    rcases band_cases hb with h'|h' <;> linarith only [h,h'.1,h'.2]
  constructor
  · intro k he
    have hl := hx.1
    rw [← he] at hl
    exact (hne k).symm.lt_of_le <| le_of_not_gt (fun hh => hg k
      ⟨lt_of_le_of_lt (min_le_right _ _) hl,lt_of_lt_of_le hh (le_max_left _ _)⟩)
  intro k he
  have hu := hx.2
  rw [← he] at hu
  exact (hne k).lt_of_le <| le_of_not_gt (fun hh => hg k
    ⟨lt_of_le_of_lt (min_le_left _ _) hh,lt_of_lt_of_le hu (le_max_right _ _)⟩)

def signedCell (i : Fin 13) (x : ℝ) : Prop :=
  ∃ s j, i = serial s j ∧ (sign s:ℝ)*|x| = x ∧
    |x| ∈ Ioo (sourcePiece j).1 (sourcePiece j).2.1

theorem positive_cell {j : Fin 7} (h : x ∈ Ioo (sourcePiece j).1 (sourcePiece j).2.1) :
    signedCell (serial true j) x := by
  have hp := lt_of_le_of_lt (source_nonneg j) h.1
  exact ⟨true,j,rfl,by simp [sign,abs_of_pos hp],by rwa [abs_of_pos hp]⟩

theorem negative_cell {j : Fin 7} (h : -x ∈ Ioo (sourcePiece j).1 (sourcePiece j).2.1) :
    signedCell (serial false j) x := by
  have hp := lt_of_le_of_lt (source_nonneg j) h.1
  have hn := neg_pos.mp hp
  exact ⟨false,j,rfl,by simp [sign,abs_of_neg hn],by rwa [abs_of_neg hn]⟩

theorem identify (i : Fin 13) (hm : x ∈ mid) (hz : x ≠ 0)
    (h : cleanLabel i x) : signedCell i x := by
  have hb : |x| < pc6.2.1 := lt_of_le_of_lt (le_of_not_gt hm : |x| ≤ 49.4) (by norm_num [pc6])
  have hl : pc0.1 = 0 := by norm_num [pc0]
  fin_cases i
  · apply negative_cell (j:=6)
    refine ⟨lt_neg.mp (h.2 (key false 5) rfl),(abs_lt.mp hb).1 |> neg_lt.mpr⟩
  · apply negative_cell (j:=5)
    refine ⟨lt_neg.mp (h.2 (key false 4) rfl),neg_lt.mpr (h.1 (key false 5) rfl)⟩
  · apply negative_cell (j:=4)
    refine ⟨lt_neg.mp (h.2 (key false 3) rfl),neg_lt.mpr (h.1 (key false 4) rfl)⟩
  · apply negative_cell (j:=3)
    refine ⟨lt_neg.mp (h.2 (key false 2) rfl),neg_lt.mpr (h.1 (key false 3) rfl)⟩
  · apply negative_cell (j:=2)
    refine ⟨lt_neg.mp (h.2 (key false 1) rfl),neg_lt.mpr (h.1 (key false 2) rfl)⟩
  · apply negative_cell (j:=1)
    refine ⟨lt_neg.mp (h.2 (key false 0) rfl),neg_lt.mpr (h.1 (key false 1) rfl)⟩
  · rcases lt_or_gt_of_ne hz with hn|hp
    · apply negative_cell (j:=0)
      exact ⟨hl.trans_lt (neg_pos.mpr hn),neg_lt.mpr (h.1 (key false 0) rfl)⟩
    · apply positive_cell (j:=0)
      exact ⟨hl.trans_lt hp,h.2 (key true 0) rfl⟩
  · apply positive_cell (j:=1)
    exact ⟨h.1 (key true 0) rfl,h.2 (key true 1) rfl⟩
  · apply positive_cell (j:=2)
    exact ⟨h.1 (key true 1) rfl,h.2 (key true 2) rfl⟩
  · apply positive_cell (j:=3)
    exact ⟨h.1 (key true 2) rfl,h.2 (key true 3) rfl⟩
  · apply positive_cell (j:=4)
    exact ⟨h.1 (key true 3) rfl,h.2 (key true 4) rfl⟩
  · apply positive_cell (j:=5)
    exact ⟨h.1 (key true 4) rfl,h.2 (key true 5) rfl⟩
  · apply positive_cell (j:=6)
    exact ⟨h.1 (key true 5) rfl,(abs_lt.mp hb).2⟩

theorem signed_ae (hd : narrow (offset θ v)) (hl : labelsOk θ v l) :
    ∀ᵐ x ∂classical.source, x ∈ mid \ moved (align (offset θ v)) →
      x ≠ 0 ∧ signedCell (l x) x := by
  have avoid (c : ℝ) : ∀ᵐ x ∂classical.source, x ≠ c := by simp [ae_iff]
  have hc : ∀ᵐ x ∂classical.source, ∀ k, x ≠ Strips.center k :=
    ae_all_iff.mpr fun _ => avoid _
  have hu : ∀ᵐ x ∂classical.source, ∀ j, x ≠ displaced θ v j :=
    ae_all_iff.mpr fun _ => avoid _
  filter_upwards [avoid 0,hc,hu] with x hz hn hv
  intro h
  have hi := hl x h.1
  exact ⟨hz,identify (l x) h.1 hz (label_order hd h.2 hn
    ⟨(hv _).symm.lt_of_le hi.1,(hv _).lt_of_le hi.2⟩)⟩

end Ledger
end Wits.Gaussian.V14.Inward.Arc
