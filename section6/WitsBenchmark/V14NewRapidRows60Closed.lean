/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows60Bounded

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Rows60Ray
set_option maxHeartbeats 35000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w q : ℝ}
variable {T : ℝ → ℝ} {r a u : ℝ}

/-- The last center is covered by the closed cell s=74, so there is no
need to import any entry of the risk calculation for s=75. -/
theorem closed_grid (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (25:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    ∃ s i j k y w, 60 ≤ s ∧ s < 75 ∧ a ∈ Icc (centerLo s) (centerHi s) ∧
      TieBox i j k q (u-(a+q)) (R (p.fit T) u) ∧
      gapFloor i j ≤ u-leftSignal T (a+q) ∧
      Necessary p false s i j k 2.5 (maxLength (centerHi s)) 0.20 0 0.46 y w := by
  rcases ha.2.lt_or_eq with ha'|ha'
  · obtain ⟨s,i,j,k,y,w,hs,_,he,hS,hh,hg,hn⟩ :=
      late_grid ht hp hk hi ⟨ha.1,by linarith only [ha']⟩ ho hq hu hc
    exact ⟨s,i,j,k,y,w,hs,hS ha',he,hh,hg,hn⟩
  have he : a ∈ Icc (centerLo 74) (centerHi 74) := by
    rw [ha']
    norm_num [centerHi,centerLo]
  have h₄ : 74 < (40:ℕ) ↔ a < 20 := by rw [ha']; norm_num
  have h₆ : 74 < (60:ℕ) ↔ a < 25 := by rw [ha']; norm_num
  obtain ⟨i,j,k,hh,hg,_⟩ := every_candidate hc hi.risk hq hu
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have hm : Marked.ThreeBounds (R (p.fit T)) a := by
    exact ⟨fun h => by linarith only [h,ha.1,le_abs_self a],
      fun h => by linarith only [h,ha.1,le_abs_self a],fun _ => hi.risk⟩
  have hn := necessary ht hp hk hi ho (by decide : 74 < (124:ℕ)) he hb h₆ hm hq hu hc hh
    (next:=false) (by simp)
  refine ⟨74,i,j,k,(∫ x, costAt p T x ∂ProbabilityTheory.cond p.source (Ioi (a+q))),
    Packet.L p.source (Iic (a+q)) T (p.fit T),by decide,by decide,he,hh,hg,?_⟩
  cases row_code hb h₄ h₆ <;> first | omega | exact hn

theorem short_stop (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hS : s < 75) (hn : Necessary p false s i j k m L β ξ c y w) : j ≤ 197 := by
  have he : ∀ t : Fin 75, Calc.Ray.stop t ≤ 198 := by decide +kernel
  have hb : Calc.Ray.stop s ≤ 198 := he ⟨s,hS⟩
  by_contra! hj
  exact stop_cell hp (late_stop s hs (by omega)) hr (by omega) hn.cuts

theorem band_departure (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (25:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    q ∈ Ico (2.525:ℝ) 4.95 := by
  obtain ⟨s,_,j,_,_,_,hs,hS,_,hh,_,hn⟩ := closed_grid ht hp hk hi ha ho hq hu hc
  have hl : (101:ℝ) ≤ j := by exact_mod_cast frontier hp (.late hs) hs hn
  have hr : (j:ℝ) ≤ 197 := by exact_mod_cast short_stop hp (.late hs) hs hS hn
  obtain ⟨hx,hy⟩ := hh.qCell
  unfold node at hx hy
  exact ⟨by linarith only [hl,hx],by linarith only [hr,hy]⟩

theorem closed_hit (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (25:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u)
    (hv : R (p.fit T) u ∈ Ico (0.27:ℝ) 0.43) :
    q ∈ Ico (3.075:ℝ) 4.95 ∧ u-(a+q) ∈ Ico (1.825:ℝ) 4.4 ∧
    ∃ s i j k y w, 60 ≤ s ∧ s < 75 ∧ 123 ≤ j ∧ j ≤ 197 ∧
      j+73 ≤ i ∧ i ≤ j+175 ∧ 27 ≤ k ∧ k < 43 ∧
      TieBox i j k q (u-(a+q)) (R (p.fit T) u) ∧
      Necessary p false s i j k 2.5 (maxLength (centerHi s)) 0.20 0 0.46 y w ∧
      Hit (10000+250*s+25*j) (i-j) k (5*i-(j+1)) := by
  obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := closed_grid ht hp hk hi ha ho hq hu hc
  have hK := risk_cell hh hv.1
  have hk' : k < 43 := by
    have hb := hh.vCell.1
    unfold floorV at hb
    exact_mod_cast (show (k:ℝ)<43 by linarith only [hv.2,hb])
  obtain ⟨hj,_,hz,_,hit⟩ := bounded_hit hp (.late hs) hs hS hK hk' hn
  have hJ := short_stop hp (.late hs) hs hS hn
  have hl := cap hp (.late hs) hs (by omega) (by omega) hn
  have ht' : i ≤ j+175 := by
    by_contra! hx
    have hu' : 176 ≤ i-j := by omega
    have := Nat.mul_le_mul hu' hu'
    omega
  refine ⟨⟨departure_expensive ht hp hk hi ⟨ha.1,by linarith only [ha.2]⟩ ho hq hu hc hv,
      (band_departure ht hp hk hi ha ho hq hu hc).2⟩,?_,
    s,i,j,k,y,w,hs,hS,hj,hJ,hz,ht',hK,hk',hh,hn,hit⟩
  have hl' : (j:ℝ)+73 ≤ i := by exact_mod_cast hz
  have hu' : (i:ℝ) ≤ (j:ℝ)+175 := by exact_mod_cast ht'
  obtain ⟨hx,hy⟩ := hh.dCell
  unfold floorD node at hx hy
  exact ⟨by linarith only [hl',hx],by linarith only [hu',hy]⟩

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
