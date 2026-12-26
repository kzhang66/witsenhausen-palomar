/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.LETrace
public import WitsBenchmark.LEFits0
public import WitsBenchmark.LEFits1
public import WitsBenchmark.LEFits2
public import WitsBenchmark.LEFits3
public import WitsBenchmark.B4_M
public import WitsBenchmark.LEWeight

@[expose] public section

/-! Lane E, summary: all facts on the literals together, in the form used by `Panels`. The thresholds and end segments are those of lane C. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan.Static
open Real
open Pan (Gd Pd Sg)
variable {m : ℕ}
/-- the tests of one panel, without the facts on its data -/
def Ran (Hs Hr : List ℕ) (m : ℕ) (g : Gd) (p : Pd) (sg : ℕ → Sg) (G : ℕ) : Prop :=
  ∃ (As : List (List ℕ)) (Ss : List (List (List ℕ))), Pan.gate p As = true ∧ Pan.cellsT g p As = true ∧ Ss.length = m+2 ∧
    (∀ j ≤ m+1, Ss.getD j [] ≠ [] ∧ Pan.segD g Hs Hr (dep m j) p As (sg j) (Ss.getD j []) = true) ∧ Pan.rowsD g p G Ss = true ∧
    Pan.extraT m p As ((List.range (m+2)).map sg) = true
theorem accepted_of {D : Desc m} {g : Gd} {p : Pd} {sg : ℕ → Sg} {Hs Hr : List ℕ} (hF : Fits D g p) (hS : ∀ j ≤ m+1, SegFits D j (sg j))
    (hT : Pan.tabT g Hs Hr = true) (h : Ran Hs Hr m g p sg D.G) : Accepted Hs Hr D := by
  obtain ⟨As,Ss,h₁,h₂,h₃,h₄,h₅⟩ := h
  exact ⟨g,p,As,sg,Ss,hF,hT,h₁,h₂,h₃,fun j hj => ⟨hS j hj,h₄ j hj⟩,h₅⟩
/-- **All panels from the runs of the tests alone** -/
theorem panels_of {Hs Hr : List ℕ} (ha : Pan.tabT Pan.gda Hs Hr = true) (hw : Pan.tabT Pan.gdw Hs Hr = true)
    (hd0 : Ran Hs Hr 11 Pan.gda Pan.pd_d0 sgf_d0 Pan.gp_d0) (hd1 : Ran Hs Hr 11 Pan.gda Pan.pd_d1 sgf_d1 Pan.gp_d1) (hd2 : Ran Hs Hr 11 Pan.gda Pan.pd_d2 sgf_d2 Pan.gp_d2) (hd3 : Ran Hs Hr 11 Pan.gda Pan.pd_d3 sgf_d3 Pan.gp_d3) (hd4 : Ran Hs Hr 11 Pan.gda Pan.pd_d4 sgf_d4 Pan.gp_d4) (hd5 : Ran Hs Hr 11 Pan.gda Pan.pd_d5 sgf_d5 Pan.gp_d5) (hd6 : Ran Hs Hr 11 Pan.gda Pan.pd_d6 sgf_d6 Pan.gp_d6) (hd7 : Ran Hs Hr 11 Pan.gda Pan.pd_d7 sgf_d7 Pan.gp_d7) (hd8 : Ran Hs Hr 11 Pan.gda Pan.pd_d8 sgf_d8 Pan.gp_d8) (hd9 : Ran Hs Hr 11 Pan.gda Pan.pd_d9 sgf_d9 Pan.gp_d9) (hd10 : Ran Hs Hr 11 Pan.gda Pan.pd_d10 sgf_d10 Pan.gp_d10) (hd11 : Ran Hs Hr 11 Pan.gda Pan.pd_d11 sgf_d11 Pan.gp_d11) (hs12 : Ran Hs Hr 11 Pan.gda Pan.pd_s12 sgf_s12 Pan.gp_s12) (hq13 : Ran Hs Hr 11 Pan.gda Pan.pd_q13 sgf_q13 Pan.gp_q13) (hx0 : Ran Hs Hr 12 Pan.gdw Pan.pd_x0 sgf_x0 Pan.gp_x0) : Panels Hs Hr where
  coarse := by
    intro j hj
    interval_cases j
    · exact ⟨_,_,_,follows_d0,accepted_of fits_d0 segs_d0 ha hd0⟩
    · exact ⟨_,_,_,follows_d1,accepted_of fits_d1 segs_d1 ha hd1⟩
    · exact ⟨_,_,_,follows_d2,accepted_of fits_d2 segs_d2 ha hd2⟩
    · exact ⟨_,_,_,follows_d3,accepted_of fits_d3 segs_d3 ha hd3⟩
    · exact ⟨_,_,_,follows_d4,accepted_of fits_d4 segs_d4 ha hd4⟩
    · exact ⟨_,_,_,follows_d5,accepted_of fits_d5 segs_d5 ha hd5⟩
    · exact ⟨_,_,_,follows_d6,accepted_of fits_d6 segs_d6 ha hd6⟩
    · exact ⟨_,_,_,follows_d7,accepted_of fits_d7 segs_d7 ha hd7⟩
    · exact ⟨_,_,_,follows_d8,accepted_of fits_d8 segs_d8 ha hd8⟩
    · exact ⟨_,_,_,follows_d9,accepted_of fits_d9 segs_d9 ha hd9⟩
    · exact ⟨_,_,_,follows_d10,accepted_of fits_d10 segs_d10 ha hd10⟩
    · exact ⟨_,_,_,follows_d11,accepted_of fits_d11 segs_d11 ha hd11⟩
  first := ⟨_,_,_,follows_s12,slopes_s12,accepted_of fits_s12 segs_s12 ha hs12⟩
  next := ⟨_,_,_,slopes_q13,accepted_of fits_q13 segs_q13 ha hq13⟩
  near := ⟨_,_,_,slope_x0,accepted_of fits_x0 segs_x0 hw hx0⟩
/-- the three layers of this lane -/
theorem layersE : WeightLayer ∧ CurveLayer ∧ ScoreLayer := ⟨weightLayer,curveLayer,scoreLayer⟩
end PanPlan.Static
end
