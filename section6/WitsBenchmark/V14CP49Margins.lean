/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP47Forward
public import WitsBenchmark.BWCP47BackBandA
public import WitsBenchmark.BWCP47BackBandB
public import WitsBenchmark.BWCP47BackLast
public import WitsBenchmark.V14CP49Edges
public import WitsBenchmark.V14NewRapidRows60Ray

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
open Calc.BackProof (Cover merge certifiedBackBandA certifiedBackBandB certifiedBackLast)
set_option maxHeartbeats 18000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
variable {T : ℝ → ℝ} {a q r u : ℝ}

/-- All the numerical upper endpoints follow from the actual prefix test.
This lemma does not assume any bound on q beyond the one in Necessary. -/
theorem row_edges (hp : p.σ=5) (hs : s < 60) (hr : RowCode s m L β ξ c)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    (s < 40 → j ≤ 181) ∧ (s = 5 ∨ s = 6 → j ≤ 179) ∧
    (7 ≤ s → s ≤ 15 → j ≤ 178) ∧ j ≤ 189 := by
  have hg := Calc.Ray.CP49.edges s (Nat.zero_le _) hs
  have hj : j < Calc.Ray.stop s := lt_of_not_ge
    (fun le => Calc.Ray.Rows60Ray.stop_cell hp hg hr le hn.cuts)
  have hx := Calc.Ray.CP49.edge_table ⟨s,hs⟩
  dsimp only at hx
  exact ⟨fun h => Nat.le_of_lt_succ (hj.trans_le (hx.1 h)),
    fun h => Nat.le_of_lt_succ (hj.trans_le (hx.2.1 h)),
    fun h₁ h₂ => Nat.le_of_lt_succ (hj.trans_le (hx.2.2.1 h₁ h₂)),
    Nat.le_of_lt_succ (hj.trans_le hx.2.2.2)⟩

theorem outside_rows (hp : p.σ=5) (hs : s < 60) (hr : RowCode s m L β ξ c)
    (h : s ≤ 6 ∨ m < 2.7 ∨ 40 ≤ s ∨ (3.65 ≤ m ∧ s ≤ 11))
    (hn : Necessary p false s i j k m L β ξ c y w) : j < i := by
  have hh := row_edges hp hs hr hn
  by_cases he : s ≤ 6
  · apply early_rows hp he _ hr hn
    have hu := hh.1 (by omega)
    by_cases h₄ : s ≤ 4
    · exact Or.inr ⟨h₄,hu⟩
    exact Or.inl (hh.2.1 (by omega))
  have hi := hn.indices.2.1
  by_contra! hij
  have hj : 101 ≤ j := by omega
  cases hr with
  | short hₛ =>
    have h₀ : Necessary p false s i j k ((width 5:ℝ)/40) (span s 5)
        ((5:ℝ)/40) (shift 5) (pad 5) y w := by
      norm_num [width,span,shift,pad] at hn ⊢
      exact hn
    rcases le_or_gt s 15 with hl|hl
    · exact block hp (by omega) hl hj hj (hh.2.2.1 (by omega) hl) hi hij certifiedBackBandA h₀
    exact block hp hl (by omega) hj hj (hh.1 hₛ) hi hij certifiedBackBandB h₀
  | medium h' =>
    norm_num at h
    omega
  | long h' =>
    have he' : s ≤ 11 := by norm_num at h;omega
    apply block hp (Nat.zero_le s) he' hj hj (hh.1 h') hi hij Calc.BackProof.certifiedBackIII
      (k:=k) (next:=false) (y:=y) (w:=w)
    norm_num [width,span,shift,pad] at hn ⊢
    exact hn
  | middle h' _ =>
    apply block hp h' (show s ≤ 59 by omega) hj hj hh.2.2.2 hi hij certifiedBackLast
      (k:=k) (next:=false) (y:=y) (w:=w)
    norm_num [width,span,shift,pad] at hn ⊢
    exact hn
  | late h' => omega

theorem outside_departure (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : a < 25) (h : a < 11.75 ∨ a-r < 2.7 ∨ 20 ≤ a ∨ (3.65 < a-r ∧ a < 13))
    (hm : Marked.ThreeBounds (R (p.fit T)) a) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    0.025 ≤ u-(a+q) := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [hi.first] : 10 ≤ a)
    (by linarith only [ha])
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have hr := row_code hb h₄ h₆
  have hn := necessary ht hp hk hi ho hs he hb h₆ hm hq hu hc hh (next:=false) (by simp)
  have h₁ := he.1
  unfold centerLo at h₁
  have hx : s ≤ 6 ∨ m < 2.7 ∨ 40 ≤ s ∨ (3.65 ≤ m ∧ s ≤ 11) := by
    rcases h with h|h|h|⟨hl,h⟩
    · have : s < 7 := by exact_mod_cast (show (s:ℝ)<7 by linarith only [h₁,h])
      exact Or.inl (by omega)
    · exact Or.inr (Or.inl (hb.range.1.trans_lt h))
    · exact Or.inr (Or.inr (Or.inl (le_of_not_gt (fun h' => not_lt_of_ge h (h₄.mp h')))))
    have he : s < 12 := by exact_mod_cast (show (s:ℝ)<12 by linarith only [h₁,h])
    have hr' := hb.range.2
    refine Or.inr (Or.inr (Or.inr ⟨?_,by omega⟩))
    rcases hb.code with hx|hx|hx
    · linarith only [hx.2.1,hr',hl]
    · linarith only [hx.2.1,hr',hl]
    rcases hx.1 with hx|hx
    · exact hx.1.ge
    linarith only [hx.2,h]
  have hji : (j:ℝ)+1 ≤ i := by exact_mod_cast outside_rows hp (h₆.mpr ha) hr hx hn
  have hd := hh.dCell.1
  unfold floorD node at hd
  linarith only [hd,hji]

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
