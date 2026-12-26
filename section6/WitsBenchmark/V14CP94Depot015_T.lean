/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP94Depot014_T
public import WitsBenchmark.BP_V14CP94Depot007_M

@[expose] public section

/- V14NewAtlasMint6926Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint6926
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_231_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint6926
end

/- V14NewAtlasMintB -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
set_option Elab.async false
private theorem p94_232_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def mint5326 : Quote := ⟨53,26,17,2029141848108050688,138316102296023400,628,367,58,129344140002308390912⟩
theorem mint5326_ok : Good mint5326 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_232_use_entries (q:=mint5326) (h:=590) (by decide +kernel) Acc.Mint5326.trialOK_here Acc.Mint5326.pricing⟩


def mint6023 : Quote := ⟨60,23,10,2720894750872158720,76717312800996182,574,394,48,254036156212971995136⟩
theorem mint6023_ok : Good mint6023 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_232_use_entries (q:=mint6023) (h:=540) (by decide +kernel) Acc.Mint6023.trialOK_here Acc.Mint6023.pricing⟩


def mint6026 : Quote := ⟨60,26,12,2490310449950789632,87952550974216437,594,376,52,161980604731240054784⟩
theorem mint6026_ok : Good mint6026 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_232_use_entries (q:=mint6026) (h:=560) (by decide +kernel) Acc.Mint6026.trialOK_here Acc.Mint6026.pricing⟩


def mint6923 : Quote := ⟨69,23,10,2605602600411473920,57373191395761381,549,388,44,218650945952879378432⟩
theorem mint6923_ok : Good mint6923 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_232_use_entries (q:=mint6923) (h:=520) (by decide +kernel) Acc.Mint6923.trialOK_here Acc.Mint6923.pricing⟩


def mint6926 : Quote := ⟨69,26,11,2490310449950789632,65294647719735961,559,385,46,202851990887364493312⟩
theorem mint6926_ok : Good mint6926 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_232_use_entries (q:=mint6926) (h:=530) (by decide +kernel) Acc.Mint6926.trialOK_here Acc.Mint6926.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasSectorCliff -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_233_partCliff0 : Clear 27000 33500 118 120 22 23 1020 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_233_partCliff1 : Clear 33500 41750 118 120 22 23 1020 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_233_partCliff2 : Clear 41750 46500 118 120 22 23 1020 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_233_partCliff3 : Clear 27000 45125 121 124 22 23 1020 :=
  cover mint5423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_233_partCliff4 : Clear 45125 46500 121 124 22 23 1020 :=
  cover mint5423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_233_partCliff5 : Clear 27000 42750 118 124 24 26 1020 :=
  cover mint5326_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_233_partCliff6 : Clear 42750 46500 118 124 24 26 1020 :=
  cover mint5326_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionCliff : Clear 27000 46500 118 124 22 26 1020 :=
  (risk_split 23 (offset_split 120 (radius_split 33500 p94_233_partCliff0 (radius_split 41750 p94_233_partCliff1 p94_233_partCliff2)) (radius_split 45125 p94_233_partCliff3 p94_233_partCliff4)) (radius_split 42750 p94_233_partCliff5 p94_233_partCliff6))
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasSectorBirch -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_234_partBirch0 : Clear 27000 36250 125 134 22 23 1020 :=
  cover mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_234_partBirch1 : Clear 36250 46500 125 134 22 23 1020 :=
  cover mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_234_partBirch2 : Clear 27000 32875 135 151 22 23 1020 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_234_partBirch3 : Clear 32875 42375 135 151 22 23 1020 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_234_partBirch4 : Clear 42375 46500 135 151 22 23 1020 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_234_partBirch5 : Clear 27000 46500 125 133 24 26 1020 :=
  cover mint5626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_234_partBirch6 : Clear 27000 44625 134 151 24 26 1020 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_234_partBirch7 : Clear 44625 46500 134 151 24 26 1020 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionBirch : Clear 27000 46500 125 151 22 26 1020 :=
  (risk_split 23 (offset_split 134 (radius_split 36250 p94_234_partBirch0 p94_234_partBirch1) (radius_split 32875 p94_234_partBirch2 (radius_split 42375 p94_234_partBirch3 p94_234_partBirch4))) (offset_split 133 p94_234_partBirch5 (radius_split 44625 p94_234_partBirch6 p94_234_partBirch7)))
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasSectorDune -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_235_partDune0 : Clear 27000 31375 152 153 22 23 1020 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune1 : Clear 31375 37375 152 153 22 23 1020 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune2 : Clear 37375 44250 152 153 22 23 1020 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune3 : Clear 44250 46500 152 153 22 23 1020 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune4 : Clear 27000 30750 154 173 22 23 1020 :=
  cover mint6923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune5 : Clear 30750 35750 154 173 22 23 1020 :=
  cover mint6923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune6 : Clear 35750 41250 154 173 22 23 1020 :=
  cover mint6923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune7 : Clear 41250 46500 154 173 22 23 1020 :=
  cover mint6923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune8 : Clear 27000 30750 174 191 22 23 1020 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune9 : Clear 30750 36750 174 191 22 23 1020 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune10 : Clear 36750 45375 174 191 22 23 1020 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune11 : Clear 45375 46500 174 191 22 23 1020 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune12 : Clear 27000 36875 152 156 24 26 1020 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune13 : Clear 36875 46500 152 156 24 26 1020 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune14 : Clear 27000 35375 157 179 24 26 1020 :=
  cover mint6926_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune15 : Clear 35375 46500 157 179 24 26 1020 :=
  cover mint6926_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune16 : Clear 27000 45125 180 191 24 26 1020 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_235_partDune17 : Clear 45125 46500 180 191 24 26 1020 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionDune : Clear 27000 46500 152 191 22 26 1020 :=
  (risk_split 23 (offset_split 153 (radius_split 31375 p94_235_partDune0 (radius_split 37375 p94_235_partDune1 (radius_split 44250 p94_235_partDune2 p94_235_partDune3))) (offset_split 173 (radius_split 30750 p94_235_partDune4 (radius_split 35750 p94_235_partDune5 (radius_split 41250 p94_235_partDune6 p94_235_partDune7))) (radius_split 30750 p94_235_partDune8 (radius_split 36750 p94_235_partDune9 (radius_split 45375 p94_235_partDune10 p94_235_partDune11))))) (offset_split 156 (radius_split 36875 p94_235_partDune12 p94_235_partDune13) (offset_split 179 (radius_split 35375 p94_235_partDune14 p94_235_partDune15) (radius_split 45125 p94_235_partDune16 p94_235_partDune17))))
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasPosition -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 28000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s i j k : ℕ}
variable {r a q u m L β ξ c y v : ℝ}


theorem late_position {next : Bool} (hp : p.σ=5) (hr : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hj : 66 ≤ j) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) :
    j+93 ≤ i ∧ i < j+225 ∧ 93 ≤ j ∧ 1020 ≤ spanGap i j ∧
    27000 ≤ Gain.Rapid.radius s j ∧ Gain.Rapid.radius s j ≤ 46500 := by
  have hb : Broad s m := Or.inl (by omega)
  have h₁ := wide_over_230 hp hr (broad_wide hb) hj hn
  have h₂ := positioned hp hr hb hj hk hn
  have hd : 93 ≤ stride s := by unfold stride;split_ifs <;> omega
  have hg : 1020 ≤ separation s := by unfold separation;split_ifs <;> omega
  have hL := Calc.Ray.length_limit hp hr hn
  have hu : lengthMilli s i ≤ 6100 := by unfold lengthMilli;split_ifs <;> decide
  obtain ⟨ht,_,_,_,hj',_⟩ := hn.indices
  unfold Position at h₂
  unfold spanGap Gain.Rapid.radius
  omega

theorem strong_data (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hc : Candidate T (R (p.fit T)) a q u)
    (hh : TieBox i j k q (u-(a+q)) (R (p.fit T) u))
    (hj : 93 ≤ j) (hg₀ : 1020 ≤ spanGap i j) (hl : j+93 ≤ i) (hl' : i < j+225)
    (hv : R (p.fit T) u < 0.27) :
    SecondData T (R (p.fit T)) (a+q) u := by
  have h₀ : 2.30 < q := by
    have hx : (93:ℝ) ≤ j := by exact_mod_cast hj
    have hy := hh.qCell.1
    unfold node at hy
    linarith only [hx,hy]
  have hg : 4.2 < u-leftSignal T (a+q) := by
    have he := (gap_valid hh hq (show u-a=u-(a+q)+q by ring) hc.gap).1
    have ha' := (span_lower hh.signal.1 hh.offset.2).trans he
    have hu' : (855:ℝ) ≤ spanGap i j := by
      exact_mod_cast (show 855 ≤ spanGap i j by omega)
    linarith only [ha',hu']
  have hd : u-(a+q) ∈ Ico (1.9:ℝ) 5.85 := by
    have he : (j:ℝ)+93 ≤ i := by exact_mod_cast hl
    have hy : (i:ℝ) < j+225 := by exact_mod_cast hl'
    have hx := hh.dCell
    unfold floorD node at hx
    exact ⟨by linarith only [he,hx.1],by linarith only [hy,hx.2]⟩
  have hu := (Saving.trace_after_pass ht hk hc.chosen hd.1 hv).1
  have he : a+q ∈ Icc (12.4:ℝ) 46.75 :=
    ⟨by linarith only [hi.first,h₀],by linarith only [ha,ho.upper]⟩
  have hh' := Incoming.continuation_row3 ht hp hk (r:=a+q)
    ⟨he.1,by linarith only [he.2]⟩
    (by rw [hu]; exact ⟨hd.1,by linarith only [hd.2]⟩)
    (by rw [hu];exact hv.le) (by rw [hu];exact hg.le)
  have hT := (Remote.canonical_policy ht).opt
  rw [hk] at hT
  obtain ⟨b,hb,hb',h₁,hs,_,_,hm⟩ := Saving.after_join (actual ht) hT hh' hu
    (by linarith only [hd.1]) hd.2
  exact ⟨hu,hv,hd,he,fun x hz => hs x ⟨hz.1,by linarith only [hb',hz.2]⟩,hm,b,hb,hb',h₁⟩


theorem actual_late (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hc : Candidate T (R (p.fit T)) a q u) (hz : 25 ≤ a)
    (hv : R (p.fit T) u < 0.27) :
    ∃ s i j k : ℕ, 60 ≤ s ∧ k < 27 ∧ 93 ≤ j ∧
      TieBox i j k q (u-(a+q)) (R (p.fit T) u) ∧
      ∃ m L β ξ c y v : ℝ, RowCode s m L β ξ c ∧ Necessary p true s i j k m L β ξ c y v := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [hz] : 10 ≤ a) ha
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have hr := row_code hb h₄ h₆
  have hn := necessary ht hp hk hi ho hs he hb h₆ ((Wits.Gaussian.V14.E5.located ht hk hp).1.vertex a hi.center)
    hq hu hc hh (next:=false) (by simp)
  have hj := first_possible (active_cell ht hi.risk hq hc hh hn)
  have hj' := (show 66 ≤ firstJ s by unfold firstJ;split_ifs <;> decide).trans hj
  have hk' : k < 27 := by
    have hx := hh.vCell.1
    unfold floorV at hx
    exact_mod_cast (show (k:ℝ) < 27 by linarith only [hx,hv])
  have hs' : 60 ≤ s := le_of_not_gt (fun h => not_lt.mpr hz (h₆.mp h))
  obtain ⟨hl,hl',hj₁,hg₀,_⟩ := late_position hp hr hs' hj' hk' hn
  have hk₂ : p.k^2=0.04 := by rw [hk];norm_num
  have hp' := strong_data ht hp hk₂ hi ha ho hq hc hh hj₁ hg₀ hl hl' hv
  exact ⟨s,i,j,k,hs',hk',hj₁,hh,_,_,_,_,_,_,_,hr,upgrade ht hp hk₂ he hq hc hh hp' hn⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end
end

/- V14NewAtlasReach191 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Gain.Second.Risk27
set_option maxHeartbeats 25000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s i j k : ℕ} {r a q u m L β ξ c y v : ℝ}

theorem clear191 : Clear 27000 46500 93 191 22 26 1020 :=
  offset_split 117 sectionAsh (offset_split 124 sectionCliff (offset_split 151 sectionBirch sectionDune))

theorem far192 (hp : p.σ=5) (hr : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hj : 66 ≤ j) (hk : k < 27) (hv : 22 ≤ k)
    (hn : Necessary p true s i j k m L β ξ c y v) :
    192 ≤ i-j ∧ i-j ≤ 224 ∧ 192 ≤ j ∧ i ≤ 2*j ∧ 1020 ≤ spanGap i j ∧
    27000 ≤ Gain.Rapid.radius s j ∧ Gain.Rapid.radius s j ≤ 46500 := by
  obtain ⟨hl,hu,_,hg,ha,hb⟩ := late_position hp hr hs hj hk hn
  have hh := Gain.Second.Risk27.offset_le hn.gate (by omega) hv
  have hd : 192 ≤ i-j := by
    by_contra! h
    exact clear191 hp (by omega) hu hv (by omega) hg ha hb (by omega) (by omega) hv (by omega) hn
  exact ⟨hd,by omega,by omega,hh,hg,ha,hb⟩

theorem late_long (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hc : Candidate T (R (p.fit T)) a q u) (hz : 25 ≤ a)
    (hv : R (p.fit T) u ∈ Ico (0.22:ℝ) 0.27) :
    4.8 ≤ q ∧ 4.8 ≤ u-(a+q) ∧ u-(a+q) < 5.625 := by
  obtain ⟨s,i,j,k,hs,hl,hj,hh,_,_,_,_,_,_,_,hr,hn⟩ :=
    actual_late ht hp hk hi ha ho hq hu hc hz hv.2
  have hv' : 22 ≤ k := by
    have hx := hh.vCell.2
    unfold floorV at hx
    by_contra! ht'
    have hy : (k:ℝ) ≤ 21 := by exact_mod_cast Nat.le_of_lt_succ ht'
    linarith only [hx,hy,hv.1]
  obtain ⟨hl',hd,hj',_⟩ := far192 hp hr hs (by omega) hl hv' hn
  have he : (j:ℝ)+192 ≤ i := by exact_mod_cast (show j+192 ≤ i by omega)
  have ht' : (i:ℝ) ≤ j+224 := by exact_mod_cast (show i ≤ j+224 by omega)
  have hj'' : (192:ℝ) ≤ j := by exact_mod_cast hj'
  have hx := hh.qCell.1
  have hy := hh.dCell
  unfold floorD node at hy
  unfold node at hx
  exact ⟨by linarith only [hx,hj''],by linarith only [he,hy.1],by linarith only [ht',hy.2]⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end
end

/- V14NewAtlasBelow25 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Gain.Second.Risk27
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s i j k b : ℕ} {r a q u m L β ξ c y v : ℝ}

namespace Tight.Short
theorem late_low (hp : p.σ=5) (hr : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hj : 66 ≤ j) (hk : k < 27)
    (hn : Necessary p true s i j k m L β ξ c y v) : k < 22 := by
  by_contra! hv
  obtain ⟨hl,hu,_,he,hg,ha,hb⟩ := far192 hp hr hs hj hk hv hn
  have hd : i < j+225 := by omega
  by_cases hh : i-j ≤ 210
  · exact sectionElm hp (by omega) hd hv (by omega) hg ha hb hl hh hv (by omega) hn
  have hm : 30000 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius; omega
  exact sectionFir hp (by omega) hd hv (by omega) hg hm hb (by omega) hu hv (by omega) hn

theorem late_iff (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hc : Candidate T (R (p.fit T)) a q u) (hz : 25 ≤ a) :
    R (p.fit T) u < 0.27 ↔ R (p.fit T) u < 0.22 := by
  refine ⟨fun hv => ?_,fun h => h.trans (by norm_num)⟩
  obtain ⟨s,i,j,k,hs,hl,hj,hh,_,_,_,_,_,_,_,hr,hn⟩ :=
    actual_late ht hp hk hi ha ho hq hu hc hz hv
  have hv' : (k:ℝ) ≤ 21 := by
    exact_mod_cast Nat.le_of_lt_succ (late_low hp hr hs (by omega) hl hn)
  have hx := hh.vCell.2
  unfold floorV at hx
  linarith only [hv',hx]

end Tight.Short

namespace Screen
def Below25 (p : Parameters) : Prop :=
  ∀ (s : Fin 60) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 5),
    Key true s b i j (22+k.val) → ¬ check p true s b i j (22+k.val)

theorem high_below (hp : p.σ=5) (hg : Key true s b i j k) (hn : check p true s b i j k) :
    s < 60 := by
  by_contra! hs
  obtain ⟨_,_,hh⟩ := Settle.restore hn
  have hz := Finset.mem_Ico.mp hg.2.2.1
  have hj := (show 66 ≤ firstJ s by unfold firstJ;split_ifs <;> decide).trans
    (le_trans (le_max_left _ _) hz.1)
  exact not_lt.mpr (above hp hg hn) (Tight.Short.late_low hp (pack hg.2.1) hs hj (below hg) hh)

theorem remaining_iff_below25 (hp : p.σ=5) : Remaining p true ↔ Below25 p := by
  rw [remaining_iff_high hp]
  constructor
  · exact fun h s => h ⟨s.val,by omega⟩
  intro h s b i j k hg hn
  exact h ⟨s.val,high_below hp hg hn⟩ b i j k hg hn

end Screen
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewAtlasMint4622Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4622
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_244_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4622
end

/- V14NewAtlasMint4623Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4623
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_250_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4623
end

/- V14NewAtlasMint4723Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4723
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_256_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4723
end

/- V14NewAtlasMint4822Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4822
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_262_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4822
end

/- V14NewAtlasMintE -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
set_option Elab.async false
private theorem p94_263_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def mint4622 : Quote := ⟨46,22,15,2375018299490104832,154833023417513710,644,374,60,154080717418745757696⟩
theorem mint4622_ok : Good mint4622 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_263_use_entries (q:=mint4622) (h:=600) (by decide +kernel) Acc.Mint4622.trialOK_here Acc.Mint4622.pricing⟩


def mint4623 : Quote := ⟨46,23,15,2375018299490104832,163814986895899050,644,378,60,170285527927451418624⟩
theorem mint4623_ok : Good mint4623 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_263_use_entries (q:=mint4623) (h:=600) (by decide +kernel) Acc.Mint4623.trialOK_here Acc.Mint4623.pricing⟩


def mint4723 : Quote := ⟨47,23,18,2029141848108050688,171512556914354180,643,373,60,150276450950936395776⟩
theorem mint4723_ok : Good mint4723 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_263_use_entries (q:=mint4723) (h:=600) (by decide +kernel) Acc.Mint4723.trialOK_here Acc.Mint4723.pricing⟩


def mint4822 : Quote := ⟨48,22,15,2375018299490104832,130677047580597661,642,364,60,119998183381895413760⟩
theorem mint4822_ok : Good mint4822 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_263_use_entries (q:=mint4822) (h:=600) (by decide +kernel) Acc.Mint4822.trialOK_here Acc.Mint4822.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end
