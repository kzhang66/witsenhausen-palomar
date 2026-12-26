/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP47Strict
public import WitsBenchmark.BWCP46BackStart
public import WitsBenchmark.BWCP46BackBase
public import WitsBenchmark.BWCP46BackNext
public import WitsBenchmark.BWCP47BackIII

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
open Calc.BackProof (Cover merge certifiedBackStart certifiedBackBase certifiedBackNext certifiedBackIII)
set_option maxHeartbeats 20000000
set_option maxRecDepth 55000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {next : Bool} {m L β ξ c y w : ℝ}
variable {T : ℝ → ℝ} {a q r u : ℝ}

theorem early_rows (hp : p.σ=5) (hs : s ≤ 6) (hu : j ≤ 179 ∨ (s ≤ 4 ∧ j ≤ 181))
    (hr : RowCode s m L β ξ c)
    (hn : Necessary p next s i j k m L β ξ c y w) : j < i := by
  have hi := hn.indices.2.1
  have hj' : j ≤ 181 := by omega
  by_contra! hij
  have hj : 101 ≤ j := by omega
  cases hr with
  | short h =>
    have hB : Cover 0 4 5 101 181 0 := merge certifiedBackStart certifiedBackBase
    have h₀ : Necessary p next s i j k ((width 5:ℝ)/40) (span s 5)
        ((5:ℝ)/40) (shift 5) (pad 5) y w := by
      norm_num [width,span,shift,pad] at hn ⊢
      exact hn
    rcases le_or_gt s 4 with hh|hh
    · exact block hp (Nat.zero_le _) hh hj hj hj' hi hij hB h₀
    exact block hp hh hs hj hj (by omega) hi hij certifiedBackNext h₀
  | medium h => exact back_seven hp hs hj hj' hi hij hn
  | long h =>
    apply block hp (Nat.zero_le s) (show s ≤ 11 by omega) hj hj hj' hi hij certifiedBackIII
      (k:=k) (next:=next) (y:=y) (w:=w)
    norm_num [width,span,shift,pad] at hn ⊢
    exact hn
  | middle h _ => omega
  | late h => omega

/-- This estimate is for every candidate, with no hypothesis on its own risk. -/
theorem departure_margin (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a)
    (ho : Reach T (R (p.fit T)) a q)
    (ha : a < 11.75) (h : q < 4.5 ∨ (a < 11.25 ∧ q < 4.55))
    (hm : Marked.ThreeBounds (R (p.fit T)) a) (hq : 1.2 < q)
    (hc : Candidate T (R (p.fit T)) a q u) : 0.025 ≤ u-(a+q) := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [hi.first] : 10 ≤ a)
    (by linarith only [ha])
  have hu : q < goal a (R (p.fit T) a) := by
    apply lt_of_lt_of_le _ (goal_bounds _ _).1
    rcases h with h|h
    · linarith only [h]
    exact h.2
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have hr := row_code hb h₄ h₆
  have hn := necessary ht hp hk hi ho hs he hb h₆ hm hq hu hc hh (next:=false) (by simp)
  have h₁ := he.1
  have h₂ := hh.qCell.1
  unfold centerLo at h₁
  unfold node at h₂
  have hs' : s ≤ 6 := by
    have : s < 7 := by exact_mod_cast (show (s:ℝ) < 7 by linarith only [ha,h₁])
    omega
  have hj : j ≤ 179 ∨ (s ≤ 4 ∧ j ≤ 181) := by
    rcases h with h|⟨h,h'⟩
    · have : j < 180 := by exact_mod_cast (show (j:ℝ) < 180 by linarith only [h,h₂])
      omega
    have h₃ : s < 5 := by exact_mod_cast (show (s:ℝ) < 5 by linarith only [h,h₁])
    have h₄' : j < 182 := by exact_mod_cast (show (j:ℝ) < 182 by linarith only [h',h₂])
    omega
  have hji : (j:ℝ)+1 ≤ i := by exact_mod_cast early_rows hp hs' hj hr hn
  have hd := hh.dCell.1
  unfold floorD node at hd
  linarith only [hd,hji]

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
