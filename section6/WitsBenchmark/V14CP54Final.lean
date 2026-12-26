/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWCP54B5S0
public import WitsBenchmark.BWCP54B5S5
public import WitsBenchmark.BWCP54B5S7
public import WitsBenchmark.BWCP54B5S12
public import WitsBenchmark.BWCP54B5S16
public import WitsBenchmark.BWCP54B5S19
public import WitsBenchmark.BWCP54B5S24
public import WitsBenchmark.BWCP54B5S32
public import WitsBenchmark.BWCP54B7S0
public import WitsBenchmark.BWCP54B7S5
public import WitsBenchmark.BWCP54B7S7
public import WitsBenchmark.BWCP54B7S12
public import WitsBenchmark.BWCP54B7S16
public import WitsBenchmark.BWCP54B7S24
public import WitsBenchmark.BWCP54B7S32
public import WitsBenchmark.BWCP54B10S0
public import WitsBenchmark.BWCP54B10S5
public import WitsBenchmark.BWCP54B10S7
public import WitsBenchmark.BWCP54B10S12
public import WitsBenchmark.BWCP54B10S18
public import WitsBenchmark.BWCP54B10S26
public import WitsBenchmark.BWCP54B10S33

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.BackProof Calc.BackProof.EarlyWindow
set_option maxHeartbeats 55000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem proved5x0 : Done 0 4 5 138 181 70 :=
  paid5from0
theorem proved5x5 : Done 5 6 5 138 179 70 :=
  paid5from5
theorem proved5x7 : Done 7 15 5 138 178 70 :=
  (glue_s paid5from7 paid5from12)
theorem proved5x16 : Done 16 39 5 138 181 70 :=
  (glue_s (glue_s paid5from16 paid5from19) (glue_s paid5from24 paid5from32))
theorem proved7x0 : Done 0 39 7 138 181 70 :=
  (glue_s (glue_s paid7from0 (glue_s paid7from5 paid7from7)) (glue_s (glue_s paid7from12 paid7from16) (glue_s paid7from24 paid7from32)))
theorem proved10x0 : Done 0 39 10 138 181 70 :=
  (glue_s (glue_s paid10from0 (glue_s paid10from5 paid10from7)) (glue_s (glue_s paid10from12 paid10from18) (glue_s paid10from26 paid10from33)))

variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

theorem below70 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : s < 40)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 70 := by
  by_contra! hk
  obtain ⟨hJ,he,ha,_⟩ := row_edges hp (by omega) hr hn
  specialize hJ hs
  have hi := (early_limits hp hr hs (by omega) hn).2.2.1
  have hj : 138 ≤ j := by
    by_contra! hj
    have hu := (Rows60.exact_price hn.gate (by omega)).1
    have := Nat.mul_le_mul (show j+1 ≤ 138 by omega) (show j+1 ≤ 138 by omega)
    omega
  cases hr with
  | short _ =>
    have hc : Necessary p false s i j k ((width 5:ℝ)/40) (span s 5)
        ((5:ℝ)/40) (shift 5) (pad 5) y w := by
      norm_num [width,span,shift,pad] at hn ⊢
      exact hn
    by_cases h4 : s ≤ 4
    · exact proved5x0 hp (by omega) (by omega) hj (by omega) hi hk hc
    by_cases h6 : s ≤ 6
    · exact proved5x5 hp (by omega) (by omega) hj (by omega) hi hk hc
    by_cases h15 : s ≤ 15
    · exact proved5x7 hp (by omega) (by omega) hj (by omega) hi hk hc
    exact proved5x16 hp (by omega) (by omega) hj (by omega) hi hk hc
  | medium _ =>
    have hc : Necessary p false s i j k ((width 7:ℝ)/40) (span s 7)
        ((7:ℝ)/40) (shift 7) (pad 7) y w := by
      norm_num [width,span,shift,pad] at hn ⊢
      exact hn
    exact proved7x0 hp (by omega) (by omega) hj (by omega) hi hk hc
  | long _ =>
    have hc : Necessary p false s i j k ((width 10:ℝ)/40) (span s 10)
        ((10:ℝ)/40) (shift 10) (pad 10) y w := by
      norm_num [width,span,shift,pad] at hn ⊢
      exact hn
    exact proved10x0 hp (by omega) (by omega) hj (by omega) hi hk hc
  | middle _ _ => omega
  | late _ => omega
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 16000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u L : ℝ}
variable {s i j k : ℕ} {m ℓ β ξ c y w : ℝ}

theorem early70 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a < 20)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (hv : 0.27 ≤ R (p.fit T) u) :
    let f := R (p.fit T)
    q ∈ Ico (2.525:ℝ) 4.55 ∧ u-(a+q) ∈ Ico (0.1:ℝ) 4.15 ∧ 3.625 ≤ u-a ∧
    deriv f u ≤ -0.008 ∧ f u < 0.70 ∧
    ∃ s i j k m M β ξ c y w, s < 40 ∧ a ∈ Icc (centerLo s) (centerHi s) ∧
      Bands a (a-r) (centerHi s) m M β ξ c ∧
      RowCode s m M β ξ c ∧ 101 ≤ j ∧ j ≤ 181 ∧ j+4 ≤ i ∧ i ≤ j+165 ∧
      620 ≤ spanGap i j ∧ j+513 ≤ spanGap i j ∧ 27 ≤ k ∧ k < 70 ∧
      TieBox i j k q (u-(a+q)) (f u) ∧
      Necessary p false s i j k m M β ξ c y w := by
  dsimp only
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [hi.first] : 10 ≤ a)
    (by linarith only [ha])
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have hr := row_code hb h₄ h₆
  have hn := necessary ht hp hk hi ho hs he hb h₆ hm hq hu hc hh (next:=false) (by simp)
  have hK := Rows60.risk_cell hh hv

  obtain ⟨hj,hJ,hd,hd',hg,hg',_⟩ := CutBills.early_limits hp hr (h₄.mpr ha) hK hn
  have hk' := CutBills.below70 hp hr (h₄.mpr ha) hn
  have hmid := CP50Entry.advance ht hp hk hi (by linarith only [ha]) hm ho hq hu hc hv
  have hlast := (CutBills.separation ht hp hk hi ho (by linarith only [ha]) hm hq hu hc).2.2 ha
  have h₃ := Wits.stationary hc.chosen ((Local.Low.actual ht).diff u).hasDerivAt
  have h₄' : (j:ℝ)+4 ≤ i := by exact_mod_cast hd
  have h₅ : (i:ℝ) ≤ j+165 := by exact_mod_cast hd'
  have h₆' : (145:ℝ) ≤ i := by
    exact_mod_cast (show 145 ≤ i by unfold spanGap at hg;omega)
  have h₇ : (k:ℝ) ≤ 69 := by exact_mod_cast (show k ≤ 69 by omega)
  obtain ⟨hD,hD'⟩ := hh.dCell
  have hq' := hh.qCell.1
  have hV := hh.vCell.2
  unfold floorD node at hD hD'
  unfold node at hq'
  unfold floorV at hV
  have hd0 : 0.1 ≤ u-(a+q) := by linarith only [hD,h₄']
  exact ⟨⟨hmid,hlast⟩,⟨hd0,by linarith only [hD',h₅]⟩,
    by linarith only [hD,hq',h₆'],by linarith only [hd0,h₃],by linarith only [hV,h₇],
    s,i,j,k,m,M,β,ξ,c,_,_,h₄.mpr ha,he,hb,hr,hj,hJ,hd,hd',hg,hg',hK,hk',hh,hn⟩
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
