/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWCP55Gap5
public import WitsBenchmark.BWCP55Gap7
public import WitsBenchmark.BWCP55Gap10
public import WitsBenchmark.V14CP53Real

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 22000000
set_option maxRecDepth 62000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

theorem span700 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : s < 40)
    (hk : 27 ≤ k) (hn : Necessary p false s i j k m L β ξ c y w) :
    700 ≤ spanGap i j := by
  obtain ⟨hj,_,hi,_,hg,_⟩ := early_limits hp hr hs hk hn
  by_cases hJ : j ≤ 170
  · cases hr with
    | short _ =>
      have hc : Necessary p false s i j k ((width 5:ℝ)/40) (span s 5)
          ((5:ℝ)/40) (shift 5) (pad 5) y w := by
        norm_num [width,span,shift,pad] at hn ⊢
        exact hn
      exact bandGap5 hp (Nat.zero_le _) (by omega) hj hJ hi hg hk hc
    | medium _ =>
      have hc : Necessary p false s i j k ((width 7:ℝ)/40) (span s 7)
          ((7:ℝ)/40) (shift 7) (pad 7) y w := by
        norm_num [width,span,shift,pad] at hn ⊢
        exact hn
      exact bandGap7 hp (Nat.zero_le _) (by omega) hj hJ hi hg hk hc
    | long _ =>
      have hc : Necessary p false s i j k ((width 10:ℝ)/40) (span s 10)
          ((10:ℝ)/40) (shift 10) (pad 10) y w := by
        norm_num [width,span,shift,pad] at hn ⊢
        exact hn
      exact bandGap10 hp (Nat.zero_le _) (by omega) hj hJ hi hg hk hc
    | middle _ _ => omega
    | late _ => omega
  unfold spanGap
  omega

theorem price_gap (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : s < 40)
    (hk : 27 ≤ k) (hn : Necessary p false s i j k m L β ξ c y w) :
    3.5 ≤ gapFloor i j := by
  have he := span700 hp hr hs hk hn
  refine le_trans ?_ (span_lower hn.indices.2.1 hn.indices.2.2.2.2.1)
  have hv : (700:ℝ) ≤ spanGap i j := by exact_mod_cast he
  linarith only [hv]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 16000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u L : ℝ}
variable {s i j k : ℕ} {m ℓ β ξ c y w : ℝ}

theorem early_gap (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a < 20)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (hv : 0.27 ≤ R (p.fit T) u) :
    4.025 ≤ u-a ∧ 3.5 ≤ u-leftSignal T (a+q) ∧ R (p.fit T) u < 0.78 := by
  obtain ⟨_,_,_,_,hV,s,i,j,k,m,M,β,ξ,c,y,w,hs,_,_,hr,hj,_,_,_,_,_,hK,_,hh,hn⟩ :=
    early78 ht hp hk hi ha ho hq hu hm hc hv
  obtain ⟨hg,hd,_⟩ := gap_valid hh hq (show u-a = u-(a+q)+q by ring) hc.gap
  have h₁ := CutBills.span700 hp hr hs hK hn
  have h₂ : 161 ≤ i := by unfold spanGap at h₁;omega
  have h₃ : 4.025 ≤ node i := by
    unfold node
    have h₄ : (161:ℝ) ≤ i := by exact_mod_cast h₂
    linarith only [h₄]
  exact ⟨h₃.trans hd.1,(CutBills.price_gap hp hr hs hK hn).trans hg,hV⟩
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
