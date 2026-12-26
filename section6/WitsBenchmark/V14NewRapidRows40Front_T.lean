/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP51Cap
public import WitsBenchmark.V14CP51Begin

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows40
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open FineGate.Force FineGate.Force.Curved.Rows60Fine
set_option maxHeartbeats 45000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem price_upper {z l u h K : ℕ}
    (hw : β=(6:ℝ)/40) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hx : K=27 ∨ 8800+(h+1)*(h+1) ≤ 400*K+(l-h)*(l-h)) (hr : K ≤ FineGate.Force.Curved.Rows60Fine.budget z l u 6 h)
    (hK : k < 27) (hd : j ≤ i) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he := (Rows60.exact_price hn.gate hd).1
  have h₁ : l-h ≤ i-j := by omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have hk : k < K := by omega
  exact FineGate.Force.Curved.Rows60Fine.discard hl hi hu hw hm hz hj hr hk (fromCell hn)

private theorem early48 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 48 ≤ j) (hJ : j ≤ 73) (hi : 111 ≤ i) (hk : k < 27)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=24) (n:=1) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 192 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have h₁ : 120 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    omega
  by_cases h133 : i ≤ 133
  · exact price_upper (l:=111) (u:=133) (K:=27) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hk (by omega) hn
  by_cases h161 : i ≤ 161
  · exact price_upper (l:=134) (u:=161) (K:=27) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hk (by omega) hn
  exact price_upper (l:=162) (u:=192) (K:=16) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hk (by omega) hn

private theorem early74 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 74 ≤ j) (hJ : j ≤ 100) (hi : 111 ≤ i) (hk : k < 27)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=29) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 237 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have h₁ : 138 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    omega
  by_cases h141 : i ≤ 141
  · exact price_upper (l:=111) (u:=141) (K:=27) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hk (by omega) hn
  by_cases h176 : i ≤ 176
  · exact price_upper (l:=142) (u:=176) (K:=27) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hk (by omega) hn
  by_cases h196 : i ≤ 196
  · exact price_upper (l:=177) (u:=196) (K:=27) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hk (by omega) hn
  by_cases h207 : i ≤ 207
  · exact price_upper (l:=197) (u:=207) (K:=24) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hk (by omega) hn
  by_cases h216 : i ≤ 216
  · exact price_upper (l:=208) (u:=216) (K:=19) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hk (by omega) hn
  by_cases h226 : i ≤ 226
  · exact price_upper (l:=217) (u:=226) (K:=14) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hk (by omega) hn
  exact price_upper (l:=227) (u:=237) (K:=8) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hk (by omega) hn

theorem front (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : 101 ≤ j := by
  by_cases h : 27 ≤ k
  · exact FineGate.Force.Curved.CP50Entry.bound hp hr h hn
  by_contra! hx
  have hi : 111 ≤ i := by
    by_contra! ht
    have := Rows60.first_ten (by omega) hn
    omega
  by_cases he : j ≤ 73
  · exact early48 hp hr hs hS hn.indices.2.2.2.1 he hi (by omega) hn
  exact early74 hp hr hs hS (by omega) (by omega) hi (by omega) hn


variable {T : ℝ → ℝ} {r a q u : ℝ}

/-- Middle cells use only the actual incoming bound at the current center. -/
theorem middle_grid (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Ico (20:ℝ) 25)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    ∃ s i j k y w, 40 ≤ s ∧ s < 60 ∧ a ∈ Icc (centerLo s) (centerHi s) ∧
      TieBox i j k q (u-(a+q)) (R (p.fit T) u) ∧
      gapFloor i j ≤ u-leftSignal T (a+q) ∧
      Necessary p false s i j k 1.9 (maxLength (centerHi s)) 0.15 0 0.46 y w := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [ha.1] : 10 ≤ a)
    (by linarith only [ha.2])
  obtain ⟨i,j,k,hh,hg,_⟩ := every_candidate hc hi.risk hq hu
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have hs' : 40 ≤ s := le_of_not_gt (fun h => not_lt.mpr ha.1 (h₄.mp h))
  have hS := h₆.mpr ha.2
  have hn := necessary ht hp hk hi ho hs he hb h₆ (marks hi (by linarith only [ha.1]))
    hq hu hc hh (next:=false) (by simp)
  refine ⟨s,i,j,k,(∫ x, costAt p T x ∂ProbabilityTheory.cond p.source (Ioi (a+q))),
    Packet.L p.source (Iic (a+q)) T (p.fit T),hs',hS,he,hh,hg,?_⟩
  cases row_code hb h₄ h₆ <;> first | omega | exact hn

theorem advance (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Ico (20:ℝ) 25)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    2.525 ≤ q := by
  obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := middle_grid ht hp hk hi ha ho hq hu hc
  have hj : (101:ℝ) ≤ j := by exact_mod_cast front hp (.middle hs hS) hs hS hn
  have hl := hh.qCell.1
  unfold node at hl
  linarith only [hj,hl]

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
