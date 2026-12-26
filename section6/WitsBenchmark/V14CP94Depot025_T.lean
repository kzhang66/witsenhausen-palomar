/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP94Depot024_T
public import WitsBenchmark.BP_V14CP94Depot007_M

@[expose] public section

/- V14NewRapidHighCloseResult -/
section
/-! The first-round risk index is at most 38 in the last 31 centers. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near PacketEstimate
open Wits.Gaussian.V14.Outer.Gap
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 24000000
set_option maxRecDepth 38000
set_option Elab.async false
variable {p : Parameters} {s i j k b : ℕ} {m L β ξ c y w : ℝ}
variable {T : ℝ → ℝ} {a r q u : ℝ} {next : Bool}

private theorem p94_470_close_distance (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hk : 39 ≤ k) (hn : Necessary p false s i j k m L β ξ c y w) : i ≤ j+178 := by
  by_contra! hi
  have hd : 179 ≤ base i j := by unfold base; omega
  have h₂ := Nat.mul_le_mul hd hd
  have hj : 194 ≤ j := by
    by_contra! hj
    have hr := risk_max s j
    have he := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
    have ha : j+1 ≤ 194 := by omega
    have hb := Nat.mul_le_mul ha ha
    omega
  have hk' : FineGate.RayCap.boundary 5450 i j ≤ k := by
    unfold FineGate.RayCap.boundary
    split
    · exact Nat.zero_le _
    rw [pow_two (base i j)]
    omega
  have ht := allBeyond s hs hn.indices.1 j hj (Calc.Ray.restrict hp hc hn)
  have hy := hn.cone
  rw [←cone_cost_mean hp] at hy
  have hx := (bill_upper hp hs hc ht (FineGate.RayCap.price hk')).trans_le hy
  linarith only [hx,hn.trial,hn.nonneg]

private theorem p94_470_close_small {t d h K : ℕ}
    (hn : Necessary p false s i j k m L β ξ c y w)
    (hs : spanGap i j < t) (hk : K ≤ k)
    (he : t < 4*h+5*(d+1)) (ht : 8800+h*h ≤ 400*K+(d+1)*(d+1)) :
    i ≤ j+d := by
  by_contra! hi
  unfold spanGap at hs
  have hx : j+1 ≤ h := by omega
  have hu := Nat.mul_le_mul hx hx
  have hc := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have hb : d+1 ≤ GateCount.base i j := by unfold GateCount.base; omega
  have hl := Nat.mul_le_mul hb hb
  have hr := risk_max s j
  omega



private theorem p94_470_close_jump {u d : ℕ} (hk : 39 ≤ k) (hd : j+d < i)
    (he : 8800+u*u ≤ 400*39+(d+1)*(d+1)) (hn : Necessary p false s i j k m L β ξ c y w) :
    u ≤ j := by
  by_contra! hj
  have hl := Nat.mul_le_mul (show j+1 ≤ u by omega) (show j+1 ≤ u by omega)
  have hd' : d+1 ≤ base i j := by unfold base; omega
  have hb := Nat.mul_le_mul hd' hd'
  have hr := risk_max s j
  have hx := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  omega

theorem close_risk (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 39 := by
  by_contra! hk
  obtain ⟨hj,_,hd⟩ := lower_bound hp hc hs hn
  have hu := best_risk hp hc hs hn
  have hr : 36575 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius; omega
  rcases le_or_gt 1300 (spanGap i j) with hl|hl
  · have hr' : j+167 < i → 37500 ≤ Gain.Rapid.radius s j := by
      intro h
      have he := p94_470_close_jump (u:=170) hk h (by decide) hn
      unfold Gain.Rapid.radius
      omega
    exact close650 hp hr hl (by omega) (p94_470_close_distance hp hc hs hk hn) hr' hk hu hn
  have he : i ≤ j+134 := p94_470_close_small (h:=157) hn hl hk (by decide) (by decide)
  have hr' : j+125 < i → 37000 ≤ Gain.Rapid.radius s j := by
    intro h
    have he' := p94_470_close_jump (u:=150) hk h (by decide) hn
    unfold Gain.Rapid.radius
    omega
  exact close560 hp hr (Tight.rise_more hp hc hs hn) (by omega) he hr' hk hu hn

theorem close_candidate (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Ioc (33.25:ℝ) 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.39 ∧ 3.325 ≤ q ∧ u-(a+q) ∈ Ico (1.9:ℝ) 5.625 ∧
      5.605 ≤ u-a-0.2*q ∧ 5.6 ≤ u-leftSignal T (a+q) := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [ha.1] : 10 ≤ a) ha.2
  have hs' : 93 ≤ s := by
    have hx := he.2
    unfold centerHi centerLo at hx
    have hy : (92:ℝ) < s := by linarith only [ha.1,hx]
    exact_mod_cast (show 92 < s by exact_mod_cast hy)
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  have hm := automatic_marks hi (by linarith only [ha.1])
  have hn := necessary ht hp hk hi ho hs he hb h₆ hm hq hu hc hh (next:=false) (by simp)


  have row := row_code hb h₄ h₆
  have hy := close_risk hp row hs' hn
  have hv := hh.vCell.2
  unfold floorV at hv
  have h₀ : (k:ℝ) ≤ 38 := by exact_mod_cast (show k ≤ 38 by omega)
  have hg := Tight.rise_more hp row hs' hn
  obtain ⟨_,hq',hd,_,_⟩ := stride_candidate ht hp hk hi ha ho hq hu hc
  refine ⟨by linarith only [hv,h₀],hq',hd,?_,?_⟩
  · unfold spanGap at hg
    have hx : (j:ℝ)+1121 ≤ 5*i := by exact_mod_cast (show j+1121 ≤ 5*i by omega)
    have hD := hh.dCell.1
    have hl := hh.qCell.1
    unfold floorD node at hD
    unfold node at hl
    linarith only [hD,hl,hx]
  have he' := (gap_valid hh hq (show u-a=u-(a+q)+q by ring) hc.gap).1
  have hg' := (span_lower hh.signal.1 hh.offset.2).trans he'
  have h₁ : (1120:ℝ) ≤ spanGap i j := by exact_mod_cast hg
  linarith only [hg',h₁]

def closeKey (next : Bool) (s b i j k : ℕ) : Prop :=
  bestKey next s b i j k ∧ (93 ≤ s → next = false → k < 39 ∧ 1120 ≤ spanGap i j)

instance (next : Bool) (s b i j k : ℕ) : Decidable (closeKey next s b i j k) := by
  unfold closeKey
  infer_instance

def CloseGrid (p : Parameters) (next : Bool) : Prop :=
  ∀ (s : Fin 124) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 160),
    closeKey next s b i j k → ¬ check p next s b i j k

theorem remaining_iff_close (hp : p.σ=5) : Remaining p next ↔ CloseGrid p next := by
  rw [remaining_iff_best hp]
  constructor
  · exact fun h s b i j k h₀ => h s b i j k h₀.1
  intro h s b i j k h₀ he
  refine h s b i j k ⟨h₀,?_⟩ he
  intro hs hx
  subst next
  obtain ⟨_,_,hn⟩ := Settle.restore he
  have hc := pack h₀.1.1.1.1.1.1.1.2.1
  exact ⟨close_risk hp hc hs hn,Tight.rise_more hp hc hs hn⟩
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewRapidHigh573Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High573
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_476_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High573
end

/- V14NewRapidHigh573 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_477_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high573 : Quote := ⟨57,38,21,1683265396725996544,168310337015646006,636,372,60,146566112156880683008⟩
theorem high573_ok : Good high573 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_477_use_entries (q:=high573) (h:=600) (by decide +kernel) Acc.High573.trialOK_here Acc.High573.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewRapidHighNarrowA -/
section
/-! The first round on closed bands of large risk. The only numerical
checks are at rectangle corners, using monotonicity of the tail bounds. -/
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 24000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem p94_478_narrowBound560_0 : Band high560 37 36575 47000 0 700 3241 := by decide +kernel
private theorem p94_478_narrowBound560_1 : Band high560 37 36575 47000 700 1475 2616 := by decide +kernel
private theorem p94_478_narrowBound560_2 : Band high560 37 36575 47000 1475 2125 2086 := by decide +kernel
private theorem p94_478_narrowBound560_3 : Band high560 37 36575 47000 2125 2525 1751 := by decide +kernel
private theorem p94_478_narrowBound560_4 : Band high560 37 36575 47000 2525 2725 1583 := by decide +kernel
private theorem p94_478_narrowBound560_5 : Band high560 37 36575 47000 2725 2825 1509 := by decide +kernel
private theorem p94_478_narrowBound560_6 : Band high560 37 36575 47000 2825 2850 1474 := by decide +kernel
private theorem p94_478_narrowBound560_7 : Band high560 37 36575 47000 2850 2875 1466 := by decide +kernel
private theorem p94_478_narrowBound560_8 : Band high560 37 36675 47000 2875 2900 1457 := by decide +kernel

theorem narrow560 (hp : p.σ=5) (hr : 36575 ≤ radius s j)
    (hg : 1120 ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hd : i ≤ j+116)
    (hr0 : j+115 < i → 36675 ≤ radius s j)
    (hk : 37 ≤ k) (hu : k < 42) :
    ¬ Necessary p false s i j k m L β ξ c y w := by
  intro hn
  have hs := hn.indices.1
  have hj := hn.indices.2.2.2.2.1
  have hR : radius s j ≤ 47000 := by unfold radius; omega
  have hg' : 20*high560.m ≤ FineGate.Force.spanGap i j := hg
  have hi : i ≤ 416 := by omega
  have hk' : k ≤ high560.k := Nat.le_of_lt_succ hu
  by_cases h0 : i ≤ j+28
  · exact exclude hp high560_ok p94_478_narrowBound560_0 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h1 : i ≤ j+59
  · exact exclude hp high560_ok p94_478_narrowBound560_1 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h2 : i ≤ j+85
  · exact exclude hp high560_ok p94_478_narrowBound560_2 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h3 : i ≤ j+101
  · exact exclude hp high560_ok p94_478_narrowBound560_3 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h4 : i ≤ j+109
  · exact exclude hp high560_ok p94_478_narrowBound560_4 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h5 : i ≤ j+113
  · exact exclude hp high560_ok p94_478_narrowBound560_5 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h6 : i ≤ j+114
  · exact exclude hp high560_ok p94_478_narrowBound560_6 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h7 : i ≤ j+115
  · exact exclude hp high560_ok p94_478_narrowBound560_7 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  exact exclude hp high560_ok p94_478_narrowBound560_8 hg' hij hi (hr0 (by omega)) hR
    (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn

private theorem p94_478_narrowBound573_0 : Band high573 37 36575 47000 0 950 3123 := by decide +kernel
private theorem p94_478_narrowBound573_1 : Band high573 37 36575 47000 950 1975 2314 := by decide +kernel
private theorem p94_478_narrowBound573_2 : Band high573 37 36575 47000 1975 2750 1720 := by decide +kernel
private theorem p94_478_narrowBound573_3 : Band high573 37 36575 47000 2750 3150 1411 := by decide +kernel
private theorem p94_478_narrowBound573_4 : Band high573 37 36575 47000 3150 3300 1286 := by decide +kernel
private theorem p94_478_narrowBound573_5 : Band high573 37 36575 47000 3300 3350 1244 := by decide +kernel
private theorem p94_478_narrowBound573_6 : Band high573 37 36575 47000 3350 3375 1230 := by decide +kernel

theorem narrow573 (hp : p.σ=5) (hr : 36575 ≤ radius s j)
    (hg : 1140 ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hd : i ≤ j+135)
    (hk : 37 ≤ k) (hu : k < 39) :
    ¬ Necessary p false s i j k m L β ξ c y w := by
  intro hn
  have hs := hn.indices.1
  have hj := hn.indices.2.2.2.2.1
  have hR : radius s j ≤ 47000 := by unfold radius; omega
  have hg' : 20*high573.m ≤ FineGate.Force.spanGap i j := hg
  have hi : i ≤ 416 := by omega
  have hk' : k ≤ high573.k := Nat.le_of_lt_succ hu
  by_cases h0 : i ≤ j+38
  · exact exclude hp high573_ok p94_478_narrowBound573_0 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h1 : i ≤ j+79
  · exact exclude hp high573_ok p94_478_narrowBound573_1 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h2 : i ≤ j+110
  · exact exclude hp high573_ok p94_478_narrowBound573_2 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h3 : i ≤ j+126
  · exact exclude hp high573_ok p94_478_narrowBound573_3 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h4 : i ≤ j+132
  · exact exclude hp high573_ok p94_478_narrowBound573_4 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h5 : i ≤ j+134
  · exact exclude hp high573_ok p94_478_narrowBound573_5 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  exact exclude hp high573_ok p94_478_narrowBound573_6 hg' hij hi hr hR
    (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
open Wits.Gaussian.V14.Geo.OuterTrial.Gain
end

/- V14NewRapidHigh733Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High733
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_484_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High733
end

/- V14NewRapidHigh733 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_485_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high733 : Quote := ⟨73,38,15,2029141848108050688,87799511328202607,578,379,50,174596326590449942528⟩
theorem high733_ok : Good high733 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_485_use_entries (q:=high733) (h:=550) (by decide +kernel) Acc.High733.trialOK_here Acc.High733.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewRapidHighNarrowB -/
section
/-! The first round on closed bands of large risk. The only numerical
checks are at rectangle corners, using monotonicity of the tail bounds. -/
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 24000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem p94_486_narrowBound650_0 : Band high650 37 36575 47000 0 450 3241 := by decide +kernel
private theorem p94_486_narrowBound650_1 : Band high650 37 36575 47000 450 1150 2822 := by decide +kernel
private theorem p94_486_narrowBound650_2 : Band high650 37 36575 47000 1150 2050 2289 := by decide +kernel
private theorem p94_486_narrowBound650_3 : Band high650 37 36575 47000 2050 2900 1785 := by decide +kernel
private theorem p94_486_narrowBound650_4 : Band high650 37 36575 47000 2900 3475 1449 := by decide +kernel
private theorem p94_486_narrowBound650_5 : Band high650 37 36575 47000 3475 3750 1277 := by decide +kernel
private theorem p94_486_narrowBound650_6 : Band high650 37 36575 47000 3750 3850 1207 := by decide +kernel

theorem narrow650 (hp : p.σ=5) (hr : 36575 ≤ radius s j)
    (hg : 1300 ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hd : i ≤ j+154)
    (hk : 37 ≤ k) (hu : k < 42) :
    ¬ Necessary p false s i j k m L β ξ c y w := by
  intro hn
  have hs := hn.indices.1
  have hj := hn.indices.2.2.2.2.1
  have hR : radius s j ≤ 47000 := by unfold radius; omega
  have hg' : 20*high650.m ≤ FineGate.Force.spanGap i j := hg
  have hi : i ≤ 416 := by omega
  have hk' : k ≤ high650.k := Nat.le_of_lt_succ hu
  by_cases h0 : i ≤ j+18
  · exact exclude hp high650_ok p94_486_narrowBound650_0 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h1 : i ≤ j+46
  · exact exclude hp high650_ok p94_486_narrowBound650_1 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h2 : i ≤ j+82
  · exact exclude hp high650_ok p94_486_narrowBound650_2 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h3 : i ≤ j+116
  · exact exclude hp high650_ok p94_486_narrowBound650_3 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h4 : i ≤ j+139
  · exact exclude hp high650_ok p94_486_narrowBound650_4 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h5 : i ≤ j+150
  · exact exclude hp high650_ok p94_486_narrowBound650_5 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  exact exclude hp high650_ok p94_486_narrowBound650_6 hg' hij hi hr hR
    (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn

private theorem p94_486_narrowBound733_0 : Band high733 37 36575 47000 0 1000 3123 := by decide +kernel
private theorem p94_486_narrowBound733_1 : Band high733 37 36575 47000 1000 2475 2279 := by decide +kernel
private theorem p94_486_narrowBound733_2 : Band high733 37 36575 47000 2475 3875 1510 := by decide +kernel
private theorem p94_486_narrowBound733_3 : Band high733 37 36575 47000 3875 4500 1102 := by decide +kernel

theorem narrow733 (hp : p.σ=5) (hr : 36575 ≤ radius s j)
    (hg : 1460 ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hd : i ≤ j+180)
    (hk : 37 ≤ k) (hu : k < 39) :
    ¬ Necessary p false s i j k m L β ξ c y w := by
  intro hn
  have hs := hn.indices.1
  have hj := hn.indices.2.2.2.2.1
  have hR : radius s j ≤ 47000 := by unfold radius; omega
  have hg' : 20*high733.m ≤ FineGate.Force.spanGap i j := hg
  have hi : i ≤ 416 := by omega
  have hk' : k ≤ high733.k := Nat.le_of_lt_succ hu
  by_cases h0 : i ≤ j+40
  · exact exclude hp high733_ok p94_486_narrowBound733_0 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h1 : i ≤ j+99
  · exact exclude hp high733_ok p94_486_narrowBound733_1 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h2 : i ≤ j+155
  · exact exclude hp high733_ok p94_486_narrowBound733_2 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  exact exclude hp high733_ok p94_486_narrowBound733_3 hg' hij hi hr hR
    (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
open Wits.Gaussian.V14.Geo.OuterTrial.Gain
end

/- V14NewRapidHighNarrowResult -/
section
/-! The four first-round gain comparisons lower the risk cap to 0.37. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near PacketEstimate
open Wits.Gaussian.V14.Outer.Gap
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 24000000
set_option maxRecDepth 38000
set_option Elab.async false
variable {p : Parameters} {s i j k b : ℕ} {m L β ξ c y w : ℝ}
variable {T : ℝ → ℝ} {a r q u : ℝ} {next : Bool}

private theorem p94_487_narrow_distance (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hk : 37 ≤ k) (hn : Necessary p false s i j k m L β ξ c y w) : i ≤ j+180 := by
  by_contra! hi
  have hd : 181 ≤ base i j := by unfold base; omega
  have h₂ := Nat.mul_le_mul hd hd
  have hj : 194 ≤ j := by
    by_contra! hj
    have hr := risk_max s j
    have he := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
    have ha : j+1 ≤ 194 := by omega
    have hb := Nat.mul_le_mul ha ha
    omega
  have hk' : FineGate.RayCap.boundary 5450 i j ≤ k := by
    unfold FineGate.RayCap.boundary
    split
    · exact Nat.zero_le _
    rw [pow_two (base i j)]
    omega
  have ht := allBeyond s hs hn.indices.1 j hj (Calc.Ray.restrict hp hc hn)
  have hy := hn.cone
  rw [←cone_cost_mean hp] at hy
  have hx := (bill_upper hp hs hc ht (FineGate.RayCap.price hk')).trans_le hy
  linarith only [hx,hn.trial,hn.nonneg]

private theorem p94_487_narrow_small {t d h K : ℕ}
    (hn : Necessary p false s i j k m L β ξ c y w)
    (hs : spanGap i j < t) (hk : K ≤ k)
    (he : t < 4*h+5*(d+1)) (ht : 8800+h*h ≤ 400*K+(d+1)*(d+1)) :
    i ≤ j+d := by
  by_contra! hi
  unfold spanGap at hs
  have hx : j+1 ≤ h := by omega
  have hu := Nat.mul_le_mul hx hx
  have hc := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have hb : d+1 ≤ GateCount.base i j := by unfold GateCount.base; omega
  have hl := Nat.mul_le_mul hb hb
  have hr := risk_max s j
  omega



private theorem p94_487_narrow_jump {u d : ℕ} (hk : 37 ≤ k) (hd : j+d < i)
    (he : 8800+u*u ≤ 400*37+(d+1)*(d+1)) (hn : Necessary p false s i j k m L β ξ c y w) :
    u ≤ j := by
  by_contra! hj
  have hl := Nat.mul_le_mul (show j+1 ≤ u by omega) (show j+1 ≤ u by omega)
  have hd' : d+1 ≤ base i j := by unfold base; omega
  have hb := Nat.mul_le_mul hd' hd'
  have hr := risk_max s j
  have hx := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  omega

theorem narrow_risk (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 37 := by
  by_contra! hk
  obtain ⟨hj,_,hd⟩ := lower_bound hp hc hs hn
  have hu := close_risk hp hc hs hn
  have hr : 36575 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius; omega
  rcases le_or_gt 1460 (spanGap i j) with h₃|h₃
  · exact narrow733 hp hr h₃ (by omega) (p94_487_narrow_distance hp hc hs hk hn) hk hu hn
  rcases le_or_gt 1300 (spanGap i j) with h₂|h₂
  · have he : i ≤ j+154 := p94_487_narrow_small (h:=172) hn h₃ hk (by decide) (by decide)
    exact narrow650 hp hr h₂ (by omega) he hk (by omega) hn
  rcases le_or_gt 1140 (spanGap i j) with h₁|h₁
  · have he : i ≤ j+135 := p94_487_narrow_small (h:=156) hn h₂ hk (by decide) (by decide)
    exact narrow573 hp hr h₁ (by omega) he hk hu hn
  have he : i ≤ j+116 := p94_487_narrow_small (h:=139) hn h₁ hk (by decide) (by decide)
  have hr' : j+115 < i → 36675 ≤ Gain.Rapid.radius s j := by
    intro h
    have he' := p94_487_narrow_jump (u:=137) hk h (by decide) hn
    unfold Gain.Rapid.radius
    omega
  exact narrow560 hp hr (Tight.rise_more hp hc hs hn) (by omega) he hr' hk (by omega) hn

theorem narrow_candidate (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Ioc (33.25:ℝ) 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.37 ∧ 3.325 ≤ q ∧ u-(a+q) ∈ Ico (1.9:ℝ) 5.625 ∧
      5.605 ≤ u-a-0.2*q ∧ 5.6 ≤ u-leftSignal T (a+q) := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [ha.1] : 10 ≤ a) ha.2
  have hs' : 93 ≤ s := by
    have hx := he.2
    unfold centerHi centerLo at hx
    have hy : (92:ℝ) < s := by linarith only [ha.1,hx]
    exact_mod_cast (show 92 < s by exact_mod_cast hy)
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  have hm := automatic_marks hi (by linarith only [ha.1])
  have hn := necessary ht hp hk hi ho hs he hb h₆ hm hq hu hc hh (next:=false) (by simp)


  have row := row_code hb h₄ h₆
  have hy := narrow_risk hp row hs' hn
  have hv := hh.vCell.2
  unfold floorV at hv
  have h₀ : (k:ℝ) ≤ 36 := by exact_mod_cast (show k ≤ 36 by omega)
  have hg := Tight.rise_more hp row hs' hn
  obtain ⟨_,hq',hd,_,_⟩ := stride_candidate ht hp hk hi ha ho hq hu hc
  refine ⟨by linarith only [hv,h₀],hq',hd,?_,?_⟩
  · unfold spanGap at hg
    have hx : (j:ℝ)+1121 ≤ 5*i := by exact_mod_cast (show j+1121 ≤ 5*i by omega)
    have hD := hh.dCell.1
    have hl := hh.qCell.1
    unfold floorD node at hD
    unfold node at hl
    linarith only [hD,hl,hx]
  have he' := (gap_valid hh hq (show u-a=u-(a+q)+q by ring) hc.gap).1
  have hg' := (span_lower hh.signal.1 hh.offset.2).trans he'
  have h₁ : (1120:ℝ) ≤ spanGap i j := by exact_mod_cast hg
  linarith only [hg',h₁]

def narrowKey (next : Bool) (s b i j k : ℕ) : Prop :=
  closeKey next s b i j k ∧ (93 ≤ s → next = false → k < 37 ∧ 1120 ≤ spanGap i j)

instance (next : Bool) (s b i j k : ℕ) : Decidable (narrowKey next s b i j k) := by
  unfold narrowKey
  infer_instance

def NarrowGrid (p : Parameters) (next : Bool) : Prop :=
  ∀ (s : Fin 124) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 160),
    narrowKey next s b i j k → ¬ check p next s b i j k

theorem remaining_iff_narrow (hp : p.σ=5) : Remaining p next ↔ NarrowGrid p next := by
  rw [remaining_iff_close hp]
  constructor
  · exact fun h s b i j k h₀ => h s b i j k h₀.1
  intro h s b i j k h₀ he
  refine h s b i j k ⟨h₀,?_⟩ he
  intro hs hx
  subst next
  obtain ⟨_,_,hn⟩ := Settle.restore he
  have hc := pack h₀.1.1.1.1.1.1.1.1.2.1
  exact ⟨narrow_risk hp hc hs hn,Tight.rise_more hp hc hs hn⟩
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewRapidHighLifted -/
section
/-! The lower pressure rises in the smaller risk interval. -/
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight
set_option maxHeartbeats 30000000
set_option maxRecDepth 38000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem p94_488_lifted133 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 133 ≤ j) (hh : j ≤ 134) (hg : 1000 ≤ spanGap i j) (hu : spanGap i j < 1140)
    (hk : k < 37) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=78) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg hu
  by_cases h249 : i ≤ 249
  · exact coarse (K:=37) (l:=227) (u:=249) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)
  exact coarse (K:=37) (l:=250) (u:=254) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)

private theorem p94_488_lifted135 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 135 ≤ j) (hh : j ≤ 139) (hg : 1000 ≤ spanGap i j) (hu : spanGap i j < 1140)
    (hk : k < 37) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=79) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg hu
  by_cases h250 : i ≤ 250
  · exact coarse (K:=37) (l:=228) (u:=250) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)
  exact coarse (K:=37) (l:=251) (u:=255) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)

private theorem p94_488_lifted140 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 140 ≤ j) (hh : j ≤ 145) (hg : 1000 ≤ spanGap i j) (hu : spanGap i j < 1140)
    (hk : k < 37) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=81) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg hu
  by_cases h251 : i ≤ 251
  · exact coarse (K:=37) (l:=229) (u:=251) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)
  exact coarse (K:=37) (l:=252) (u:=257) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)

private theorem p94_488_lifted146 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 146 ≤ j) (hh : j ≤ 154) (hg : 1000 ≤ spanGap i j) (hu : spanGap i j < 1140)
    (hk : k < 37) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=83) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg hu
  by_cases h253 : i ≤ 253
  · exact coarse (K:=37) (l:=230) (u:=253) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)
  exact coarse (K:=37) (l:=254) (u:=258) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)

private theorem p94_488_lifted155 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 155 ≤ j) (hh : j ≤ 174) (hg : 1000 ≤ spanGap i j) (hu : spanGap i j < 1140)
    (hk : k < 37) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=86) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg hu
  by_cases h256 : i ≤ 256
  · exact coarse (K:=37) (l:=232) (u:=256) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)
  exact coarse (K:=37) (l:=257) (u:=262) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)

private theorem p94_488_lifted175 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 175 ≤ j) (hh : j ≤ 204) (hg : 1000 ≤ spanGap i j) (hu : spanGap i j < 1140)
    (hk : k < 37) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=94) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg hu
  by_cases h262 : i ≤ 262
  · exact coarse (K:=37) (l:=236) (u:=262) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)
  exact coarse (K:=37) (l:=263) (u:=268) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)

theorem rise_again (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : 1140 ≤ spanGap i j := by
  by_contra! hu
  obtain ⟨hj,hg,_⟩ := Screen.lower_bound hp hc hs hn
  have hk := Screen.narrow_risk hp hc hs hn
  by_cases h134 : j ≤ 134
  · exact p94_488_lifted133 hp hc hs (by omega) h134 hg hu hk hn
  by_cases h139 : j ≤ 139
  · exact p94_488_lifted135 hp hc hs (by omega) h139 hg hu hk hn
  by_cases h145 : j ≤ 145
  · exact p94_488_lifted140 hp hc hs (by omega) h145 hg hu hk hn
  by_cases h154 : j ≤ 154
  · exact p94_488_lifted146 hp hc hs (by omega) h154 hg hu hk hn
  by_cases h174 : j ≤ 174
  · exact p94_488_lifted155 hp hc hs (by omega) h174 hg hu hk hn
  by_cases h204 : j ≤ 204
  · exact p94_488_lifted175 hp hc hs (by omega) h204 hg hu hk hn
  have hd := Screen.first_stride hp hc hs hn
  unfold spanGap at hu
  omega

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end

/- V14NewRapidHighScaled -/
section
/-! A tested price remains valid after restricting the risk range. -/
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option Elab.async false

theorem limit_quote {q : Quote} (h : Good q) {k : ℕ} (hk : k ≤ q.k) :
    Good {q with k := k} := by
  obtain ⟨a,b,c,d,e,f,g,i,j,l,m,n,t,w⟩ := h
  refine ⟨a,b,c,d,e,f,g,i,j,l,m,n,?_,w⟩
  exact lt_of_le_of_lt
    (Nat.mul_le_mul_right Saving.Hard.Price.Acc.Q (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hk 1))) t

def high571 : Quote := {high573 with k := 35}
def high572 : Quote := {high573 with k := 36}
def high736 : Quote := {high733 with k := 36}

theorem high571_ok : Good high571 := limit_quote high573_ok (k:=35) (by decide)
theorem high572_ok : Good high572 := limit_quote high573_ok (k:=36) (by decide)
theorem high736_ok : Good high736 := limit_quote high733_ok (k:=36) (by decide)

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewRapidHighClearA -/
section
/-! The first round on closed bands of large risk. The only numerical
checks are at rectangle corners, using monotonicity of the tail bounds. -/
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 24000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem p94_490_clearBound571_0 : Band high571 35 36575 47000 0 800 3001 := by decide +kernel
private theorem p94_490_clearBound571_1 : Band high571 35 36575 47000 800 1675 2305 := by decide +kernel
private theorem p94_490_clearBound571_2 : Band high571 35 36575 47000 1675 2375 1761 := by decide +kernel
private theorem p94_490_clearBound571_3 : Band high571 35 36575 47000 2375 2775 1452 := by decide +kernel
private theorem p94_490_clearBound571_4 : Band high571 35 36575 47000 2775 2975 1312 := by decide +kernel
private theorem p94_490_clearBound571_5 : Band high571 35 36575 47000 2975 3050 1251 := by decide +kernel

theorem clear571 (hp : p.σ=5) (hr : 36575 ≤ radius s j)
    (hg : 1140 ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hd : i ≤ j+122)
    (hk : 35 ≤ k) (hu : k < 36) :
    ¬ Necessary p false s i j k m L β ξ c y w := by
  intro hn
  have hs := hn.indices.1
  have hj := hn.indices.2.2.2.2.1
  have hR : radius s j ≤ 47000 := by unfold radius; omega
  have hg' : 20*high571.m ≤ FineGate.Force.spanGap i j := hg
  have hi : i ≤ 416 := by omega
  have hk' : k ≤ high571.k := Nat.le_of_lt_succ hu
  by_cases h0 : i ≤ j+32
  · exact exclude hp high571_ok p94_490_clearBound571_0 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h1 : i ≤ j+67
  · exact exclude hp high571_ok p94_490_clearBound571_1 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h2 : i ≤ j+95
  · exact exclude hp high571_ok p94_490_clearBound571_2 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h3 : i ≤ j+111
  · exact exclude hp high571_ok p94_490_clearBound571_3 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h4 : i ≤ j+119
  · exact exclude hp high571_ok p94_490_clearBound571_4 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  exact exclude hp high571_ok p94_490_clearBound571_5 hg' hij hi hr hR
    (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn

private theorem p94_490_clearBound572_0 : Band high572 36 36575 47000 0 900 3042 := by decide +kernel
private theorem p94_490_clearBound572_1 : Band high572 36 36575 47000 900 1875 2272 := by decide +kernel
private theorem p94_490_clearBound572_2 : Band high572 36 36575 47000 1875 2625 1698 := by decide +kernel
private theorem p94_490_clearBound572_3 : Band high572 36 36575 47000 2625 3000 1393 := by decide +kernel
private theorem p94_490_clearBound572_4 : Band high572 36 36575 47000 3000 3025 1273 := by decide +kernel

theorem clear572 (hp : p.σ=5) (hr : 36575 ≤ radius s j)
    (hg : 1140 ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hd : i ≤ j+121)
    (hk : 36 ≤ k) (hu : k < 37) :
    ¬ Necessary p false s i j k m L β ξ c y w := by
  intro hn
  have hs := hn.indices.1
  have hj := hn.indices.2.2.2.2.1
  have hR : radius s j ≤ 47000 := by unfold radius; omega
  have hg' : 20*high572.m ≤ FineGate.Force.spanGap i j := hg
  have hi : i ≤ 416 := by omega
  have hk' : k ≤ high572.k := Nat.le_of_lt_succ hu
  by_cases h0 : i ≤ j+36
  · exact exclude hp high572_ok p94_490_clearBound572_0 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h1 : i ≤ j+75
  · exact exclude hp high572_ok p94_490_clearBound572_1 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h2 : i ≤ j+105
  · exact exclude hp high572_ok p94_490_clearBound572_2 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h3 : i ≤ j+120
  · exact exclude hp high572_ok p94_490_clearBound572_3 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  exact exclude hp high572_ok p94_490_clearBound572_4 hg' hij hi hr hR
    (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
open Wits.Gaussian.V14.Geo.OuterTrial.Gain
end

/- V14NewRapidHigh596Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High596
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_496_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High596
end

/- V14NewRapidHigh596 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_497_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high596 : Quote := ⟨59,36,20,1683265396725996544,156771043462802525,624,371,58,142947381954091745280⟩
theorem high596_ok : Good high596 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_497_use_entries (q:=high596) (h:=590) (by decide +kernel) Acc.High596.trialOK_here Acc.High596.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end
