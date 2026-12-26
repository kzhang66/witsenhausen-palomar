/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows60Narrow
public import WitsBenchmark.V14NewRapidRows60FastTest61
public import WitsBenchmark.V14NewRapidRows60FastMid61
public import WitsBenchmark.V14NewRapidRows60FastBarrier60

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open FineGate.Force FineGate.Force.Curved.Rows60Fine
set_option maxHeartbeats 35000000
set_option maxRecDepth 48000
set_option Elab.async false

variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w q : ℝ}
variable {T : ℝ → ℝ} {r a u : ℝ}

private theorem short_bound {K J Z : ℕ} (hg : priceGate i j k) (hl : j ≤ i)
    (hd : i < j+Z) (hk : k < K) (h : 2000*K+5*Z^2 ≤ 4*J^2) : j < J := by
  by_contra! hj
  have hh : 4*(j:ℤ)^2 < 2000*((k:ℤ)+1)+
      5*(if 0 ≤ (i:ℤ)-j then ((i:ℤ)-j+1)^2 else ((i:ℤ)-j)^2) := hg.2.2
  rw [if_pos (by omega : 0 ≤ (i:ℤ)-j)] at hh
  have hb := pow_le_pow_left₀ (by omega : 0 ≤ (i:ℤ)-j+1)
    (by omega : (i:ℤ)-j+1 ≤ Z) 2
  have ht := pow_le_pow_left₀ (by omega : 0 ≤ (J:ℤ))
    (by omega : (J:ℤ) ≤ j) 2
  have hs : 2000*(K:ℤ)+5*(Z:ℤ)^2 ≤ 4*(J:ℤ)^2 := by exact_mod_cast h
  have hk' : (k:ℤ)+1 ≤ K := by omega
  linarith only [hh,hb,ht,hk',hs]

theorem geometry (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hk : 27 ≤ k) (hK : k < 43) (hJ : j ≤ 200) (hd : j+10 ≤ i)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    123 ≤ j ∧ 1000 ≤ spanGap i j := by
  have hj := high_offset hp hr hs hk hK hJ hn
  rcases le_or_gt 126 (i-j) with hz|hz
  · have hx := (exact_price hn.gate (by omega)).1
    have he := Nat.mul_le_mul hz hz
    have hj : 133 ≤ j := by
      by_contra! hj
      have hb := Nat.mul_le_mul (show j+1 ≤ 133 by omega) (show j+1 ≤ 133 by omega)
      omega
    unfold spanGap
    omega
  refine ⟨hj,?_⟩
  rcases le_or_gt 131 j with hl|hl
  · have h900 : 900 ≤ spanGap i j := by
      by_contra! ht
      have hb : i < j+53 ∨ j < 160 := by unfold spanGap at ht; omega
      have hu : j < 160 := hb.elim
        (fun hd' => short_bound hn.gate (by omega) hd' hK (by decide)) id
      exact ridge60 hp hr hs hl (by omega) hd (by unfold spanGap at ht; omega) ht hn
    have h960 : 960 ≤ spanGap i j := by
      by_contra! ht
      exact rise960 hp hr hs hl hJ hd hz h900 ht (by omega) hn
    have h980 : 980 ≤ spanGap i j := by
      by_contra! ht
      exact rise980 hp hr hs hl hJ hd hz h960 ht (by omega) hn
    by_contra! ht
    exact rise1000 hp hr hs hl hJ hd hz h980 ht (by omega) hn
  by_contra! ht
  exact center60 hp hr hs hj (by omega) hd hz ht hK hn

theorem exact_thresholds (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hk : 27 ≤ k) (hK : k < 43) (hJ : j ≤ 200) (hd : j+10 ≤ i)
    (he : k < 42 ∨ j ≤ 167 ∨ j+76 ≤ i)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    123 ≤ j ∧ j+76 ≤ i ∧ Thresholds k (5*i-(j+1)) := by
  obtain ⟨hj,hg⟩ := geometry hp hr hs hk hK hJ hd hn
  have hw : j+76 ≤ i := by
    by_contra! hl
    have hj₁ : j ≤ 167 := by
      rcases he with hx|hx|hx
      · have := short_bound (J:=168) hn.gate (by omega) hl hx (by decide)
        omega
      · exact hx
      omega
    exact speed60 hp hr hs (by unfold spanGap at hg; omega) hj₁
      (by unfold spanGap at hg; omega) (by omega) hg hK hn
  have hfar : spanGap i j < 1140 → i-j < 126 := by
    intro hx
    by_contra! hz
    exact not_le.mpr hx (corner (t:=133) hk hz (by decide) (by decide)
      (exact_price hn.gate (by omega)))
  have h1020 : 1020 ≤ spanGap i j := by
    by_contra! ht
    exact tier1020 hp hr hs hj (by unfold spanGap at ht; omega)
      hw (hfar (by omega)) hg ht hK hn
  have h1040 (ht : k < 39) : 1040 ≤ spanGap i j := by
    by_contra! hx
    exact tier1040 hp hr hs hj (by unfold spanGap at hx; omega)
      hw (hfar (by omega)) h1020 hx ht hn
  have h1060 (ht : k < 34) : 1060 ≤ spanGap i j := by
    by_contra! hx
    exact tier1060 hp hr hs hj (by unfold spanGap at hx; omega)
      hw (hfar (by omega)) (h1040 (by omega)) hx ht hn
  have h1080 (ht : k < 29) : 1080 ≤ spanGap i j := by
    by_contra! hx
    exact tier1080 hp hr hs hj (by unfold spanGap at hx; omega)
      hw (hfar (by omega)) (h1060 (by omega)) hx ht hn
  exact ⟨hj,hw,h1020,h1040,h1060,h1080⟩

/-- At k=42, j≥168 and width below 76, the signed price comparison
forces width 73…75. This small rectangle can use high994 as well. -/
private theorem thin42 : Band high994 42 29200 33500 1825 1875 1928 := by decide +kernel

theorem real_width_hit (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hS : s < 75) (hk : 27 ≤ k) (hK : k < 43) (hJ : j ≤ 200)
    (hcap : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    123 ≤ j ∧ j+73 ≤ i ∧ i ≤ 416 ∧ Hit (10000+250*s+25*j) (i-j) k (5*i-(j+1)) := by
  have hd := displacement hp hr hs hK hJ hn
  have hi : i ≤ 416 := by
    by_contra! hx
    have hx' := Nat.mul_le_mul (show 217 ≤ i-j by omega) (show 217 ≤ i-j by omega)
    omega
  by_cases he : k < 42 ∨ j ≤ 167 ∨ j+76 ≤ i
  · obtain ⟨hj,hz,hg⟩ := exact_thresholds hp hr hs hk hK hJ hd he hn
    exact ⟨hj,by omega,hi,necessary_hit hs hS hj hJ hz hk hK hcap hg hn⟩
  have hz : j+73 ≤ i := by
    by_contra! hx
    have := short_bound (J:=168) hn.gate (by omega) hx hK (by decide)
    omega
  refine ⟨by omega,hz,hi,?_⟩
  exact Hit.late .usehigh994 thin42 (by change 20*51 ≤ _; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by change k ≤ 42; omega)

theorem expensive_hit (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Ico (25:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u)
    (hv : R (p.fit T) u ∈ Ico (0.27:ℝ) 0.43)
    (hc' : q < 4.525 ∨ q < 5.025 ∧ R (p.fit T) u + 0.04*(u-(a+q))^2 < 1.0404) :
    ∃ s i j k y w, 60 ≤ s ∧ s < 75 ∧ 123 ≤ j ∧ j ≤ 200 ∧
      j+73 ≤ i ∧ i ≤ 416 ∧ 27 ≤ k ∧ k < 43 ∧
      TieBox i j k q (u-(a+q)) (R (p.fit T) u) ∧
      Necessary p false s i j k 2.5 (maxLength (centerHi s)) 0.20 0 0.46 y w ∧
      Hit (10000+250*s+25*j) (i-j) k (5*i-(j+1)) := by
  obtain ⟨s,i,j,k,y,w,hs,_,_,hS,hh,_,hn⟩ :=
    late_grid ht hp hk hi ⟨ha.1,by linarith only [ha.2]⟩ ho hq hu hc
  have hK := risk_cell hh hv.1
  have hk' : k < 43 := by
    have hb := hh.vCell.1
    unfold floorV at hb
    exact_mod_cast (show (k:ℝ)<43 by linarith only [hv.2,hb])
  have hl := hh.qCell.1
  unfold node at hl
  have hq' : q < 5.025 := hc'.elim (fun h => by linarith only [h]) And.left
  have hJ : j ≤ 200 := by
    have h : j < 201 := by exact_mod_cast (show (j:ℝ)<201 by linarith only [hl,hq'])
    omega
  have hd := displacement hp (.late hs) hs hk' hJ hn
  have ht' : 250000*k + 625*((i-j)*(i-j)) < 5100^2 := by
    rcases hc' with hx|hx
    · have h : j < 181 := by exact_mod_cast (show (j:ℝ)<181 by linarith only [hl,hx])
      exact gate_cap hn.gate (by omega) (by omega)
    exact real_cap hh (by omega) hx.2
  obtain ⟨hj,hz,he,hit⟩ := real_width_hit hp (.late hs) hs (hS ha.2) hK hk' hJ ht' hn
  exact ⟨s,i,j,k,y,w,hs,hS ha.2,hj,hJ,hz,he,hK,hk',hh,hn,hit⟩

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
