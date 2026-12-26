/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWCP53Below

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 16000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u L : ℝ}
variable {s i j k : ℕ} {m ℓ β ξ c y w : ℝ}

theorem early78 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a < 20)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (hv : 0.27 ≤ R (p.fit T) u) :
    let f := R (p.fit T)
    q ∈ Ico (2.525:ℝ) 4.55 ∧ u-(a+q) ∈ Ico (0.1:ℝ) 4.15 ∧ 3.625 ≤ u-a ∧
    deriv f u ≤ -0.008 ∧ f u < 0.78 ∧
    ∃ s i j k m M β ξ c y w, s < 40 ∧ a ∈ Icc (centerLo s) (centerHi s) ∧
      Bands a (a-r) (centerHi s) m M β ξ c ∧
      RowCode s m M β ξ c ∧ 101 ≤ j ∧ j ≤ 181 ∧ j+4 ≤ i ∧ i ≤ j+165 ∧
      620 ≤ spanGap i j ∧ j+513 ≤ spanGap i j ∧ 27 ≤ k ∧ k < 78 ∧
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
  have hk' := CutBills.below78 hp hr (h₄.mpr ha) hn
  have hmid := CP50Entry.advance ht hp hk hi (by linarith only [ha]) hm ho hq hu hc hv
  have hlast := (CutBills.separation ht hp hk hi ho (by linarith only [ha]) hm hq hu hc).2.2 ha
  have h₃ := Wits.stationary hc.chosen ((Local.Low.actual ht).diff u).hasDerivAt
  have h₄' : (j:ℝ)+4 ≤ i := by exact_mod_cast hd
  have h₅ : (i:ℝ) ≤ j+165 := by exact_mod_cast hd'
  have h₆' : (145:ℝ) ≤ i := by
    exact_mod_cast (show 145 ≤ i by unfold spanGap at hg;omega)
  have h₇ : (k:ℝ) ≤ 77 := by exact_mod_cast (show k ≤ 77 by omega)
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
