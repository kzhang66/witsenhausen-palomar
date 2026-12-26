/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP94Depot025_T
public import WitsBenchmark.V14EarlyKnot
public import WitsBenchmark.BP_V14CP94Depot007_M

@[expose] public section

/- V14NewRapidHigh646Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High646
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_503_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High646
end

/- V14NewRapidHigh646 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_504_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high646 : Quote := ⟨64,36,18,1798557547186681344,124280909867841330,602,378,54,170285527927451418624⟩
theorem high646_ok : Good high646 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_504_use_entries (q:=high646) (h:=570) (by decide +kernel) Acc.High646.trialOK_here Acc.High646.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewRapidHighClearB -/
section
/-! The first round on closed bands of large risk. The only numerical
checks are at rectangle corners, using monotonicity of the tail bounds. -/
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 24000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem p94_505_clearBound596_0 : Band high596 35 36575 47000 0 850 3042 := by decide +kernel
private theorem p94_505_clearBound596_1 : Band high596 35 36575 47000 850 1825 2308 := by decide +kernel
private theorem p94_505_clearBound596_2 : Band high596 35 36575 47000 1825 2625 1722 := by decide +kernel
private theorem p94_505_clearBound596_3 : Band high596 35 36575 47000 2625 3075 1393 := by decide +kernel
private theorem p94_505_clearBound596_4 : Band high596 35 36575 47000 3075 3275 1251 := by decide +kernel
private theorem p94_505_clearBound596_5 : Band high596 35 36575 47000 3275 3350 1195 := by decide +kernel

theorem clear596 (hp : p.σ=5) (hr : 36575 ≤ radius s j)
    (hg : 1180 ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hd : i ≤ j+134)
    (hk : 35 ≤ k) (hu : k < 37) :
    ¬ Necessary p false s i j k m L β ξ c y w := by
  intro hn
  have hs := hn.indices.1
  have hj := hn.indices.2.2.2.2.1
  have hR : radius s j ≤ 47000 := by unfold radius; omega
  have hg' : 20*high596.m ≤ FineGate.Force.spanGap i j := hg
  have hi : i ≤ 416 := by omega
  have hk' : k ≤ high596.k := Nat.le_of_lt_succ hu
  by_cases h0 : i ≤ j+34
  · exact exclude hp high596_ok p94_505_clearBound596_0 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h1 : i ≤ j+73
  · exact exclude hp high596_ok p94_505_clearBound596_1 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h2 : i ≤ j+105
  · exact exclude hp high596_ok p94_505_clearBound596_2 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h3 : i ≤ j+123
  · exact exclude hp high596_ok p94_505_clearBound596_3 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h4 : i ≤ j+131
  · exact exclude hp high596_ok p94_505_clearBound596_4 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  exact exclude hp high596_ok p94_505_clearBound596_5 hg' hij hi hr hR
    (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn

private theorem p94_505_clearBound646_0 : Band high646 35 36575 47000 0 900 3042 := by decide +kernel
private theorem p94_505_clearBound646_1 : Band high646 35 36575 47000 900 2050 2272 := by decide +kernel
private theorem p94_505_clearBound646_2 : Band high646 35 36575 47000 2050 3025 1618 := by decide +kernel
private theorem p94_505_clearBound646_3 : Band high646 35 36575 47000 3025 3550 1265 := by decide +kernel
private theorem p94_505_clearBound646_4 : Band high646 35 36575 47000 3550 3775 1125 := by decide +kernel
private theorem p94_505_clearBound646_5 : Band high646 35 36575 47000 3775 3850 1073 := by decide +kernel
private theorem p94_505_clearBound646_6 : Band high646 35 36575 47000 3850 3875 1057 := by decide +kernel

theorem clear646 (hp : p.σ=5) (hr : 36575 ≤ radius s j)
    (hg : 1280 ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hd : i ≤ j+155)
    (hk : 35 ≤ k) (hu : k < 37) :
    ¬ Necessary p false s i j k m L β ξ c y w := by
  intro hn
  have hs := hn.indices.1
  have hj := hn.indices.2.2.2.2.1
  have hR : radius s j ≤ 47000 := by unfold radius; omega
  have hg' : 20*high646.m ≤ FineGate.Force.spanGap i j := hg
  have hi : i ≤ 416 := by omega
  have hk' : k ≤ high646.k := Nat.le_of_lt_succ hu
  by_cases h0 : i ≤ j+36
  · exact exclude hp high646_ok p94_505_clearBound646_0 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h1 : i ≤ j+82
  · exact exclude hp high646_ok p94_505_clearBound646_1 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h2 : i ≤ j+121
  · exact exclude hp high646_ok p94_505_clearBound646_2 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h3 : i ≤ j+142
  · exact exclude hp high646_ok p94_505_clearBound646_3 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h4 : i ≤ j+151
  · exact exclude hp high646_ok p94_505_clearBound646_4 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h5 : i ≤ j+154
  · exact exclude hp high646_ok p94_505_clearBound646_5 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  exact exclude hp high646_ok p94_505_clearBound646_6 hg' hij hi hr hR
    (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn

private theorem p94_505_clearBound736_0 : Band high736 35 36575 47000 0 750 3042 := by decide +kernel
private theorem p94_505_clearBound736_1 : Band high736 35 36575 47000 750 1925 2383 := by decide +kernel
private theorem p94_505_clearBound736_2 : Band high736 35 36575 47000 1925 3200 1675 := by decide +kernel
private theorem p94_505_clearBound736_3 : Band high736 35 36575 47000 3200 4025 1215 := by decide +kernel
private theorem p94_505_clearBound736_4 : Band high736 35 36575 47000 4025 4375 1020 := by decide +kernel
private theorem p94_505_clearBound736_5 : Band high736 35 36575 47000 4375 4475 954 := by decide +kernel
private theorem p94_505_clearBound736_6 : Band high736 35 37750 47000 4475 4575 936 := by decide +kernel

theorem clear736 (hp : p.σ=5) (hr : 36575 ≤ radius s j)
    (hg : 1460 ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hd : i ≤ j+183)
    (hr0 : j+179 < i → 37750 ≤ radius s j)
    (hk : 35 ≤ k) (hu : k < 37) :
    ¬ Necessary p false s i j k m L β ξ c y w := by
  intro hn
  have hs := hn.indices.1
  have hj := hn.indices.2.2.2.2.1
  have hR : radius s j ≤ 47000 := by unfold radius; omega
  have hg' : 20*high736.m ≤ FineGate.Force.spanGap i j := hg
  have hi : i ≤ 416 := by omega
  have hk' : k ≤ high736.k := Nat.le_of_lt_succ hu
  by_cases h0 : i ≤ j+30
  · exact exclude hp high736_ok p94_505_clearBound736_0 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h1 : i ≤ j+77
  · exact exclude hp high736_ok p94_505_clearBound736_1 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h2 : i ≤ j+128
  · exact exclude hp high736_ok p94_505_clearBound736_2 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h3 : i ≤ j+161
  · exact exclude hp high736_ok p94_505_clearBound736_3 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h4 : i ≤ j+175
  · exact exclude hp high736_ok p94_505_clearBound736_4 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h5 : i ≤ j+179
  · exact exclude hp high736_ok p94_505_clearBound736_5 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  exact exclude hp high736_ok p94_505_clearBound736_6 hg' hij hi (hr0 (by omega)) hR
    (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
open Wits.Gaussian.V14.Geo.OuterTrial.Gain
end

/- V14NewRapidHighClearResult -/
section
/-! Risk at most 0.35 makes the first-grid lower price available. -/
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

private theorem p94_506_clear_distance (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hk : 35 ≤ k) (hn : Necessary p false s i j k m L β ξ c y w) : i ≤ j+183 := by
  by_contra! hi
  have hd : 184 ≤ base i j := by unfold base; omega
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

private theorem p94_506_clear_small {t d h K : ℕ}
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



private theorem p94_506_clear_jump {u d : ℕ} (hk : 35 ≤ k) (hd : j+d < i)
    (he : 8800+u*u ≤ 400*35+(d+1)*(d+1)) (hn : Necessary p false s i j k m L β ξ c y w) :
    u ≤ j := by
  by_contra! hj
  have hl := Nat.mul_le_mul (show j+1 ≤ u by omega) (show j+1 ≤ u by omega)
  have hd' : d+1 ≤ base i j := by unfold base; omega
  have hb := Nat.mul_le_mul hd' hd'
  have hr := risk_max s j
  have hx := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  omega

theorem clear_risk (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 35 := by
  by_contra! hk
  obtain ⟨hj,_,hd⟩ := lower_bound hp hc hs hn
  have hu := narrow_risk hp hc hs hn
  have hr : 36575 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius; omega
  rcases le_or_gt 1460 (spanGap i j) with h₃|h₃
  · have hr' : j+179 < i → 37750 ≤ Gain.Rapid.radius s j := by
      intro h
      have he' := p94_506_clear_jump (u:=180) hk h (by decide) hn
      unfold Gain.Rapid.radius
      omega
    exact clear736 hp hr h₃ (by omega) (p94_506_clear_distance hp hc hs hk hn) hr' hk hu hn
  rcases le_or_gt 1280 (spanGap i j) with h₂|h₂
  · have he : i ≤ j+155 := p94_506_clear_small (h:=171) hn h₃ hk (by decide) (by decide)
    exact clear646 hp hr h₂ (by omega) he hk hu hn
  rcases le_or_gt 1180 (spanGap i j) with h₁|h₁
  · have he : i ≤ j+134 := p94_506_clear_small (h:=152) hn h₂ hk (by decide) (by decide)
    exact clear596 hp hr h₁ (by omega) he hk hu hn
  have hg := Tight.rise_again hp hc hs hn
  rcases le_or_gt 36 k with h₀|h₀
  · have he : i ≤ j+121 := p94_506_clear_small (h:=143) hn h₁ h₀ (by decide) (by decide)
    exact clear572 hp hr hg (by omega) he h₀ hu hn
  have he : i ≤ j+122 := p94_506_clear_small (h:=142) hn h₁ hk (by decide) (by decide)
  exact clear571 hp hr hg (by omega) he hk h₀ hn

theorem clear_candidate (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Ioc (33.25:ℝ) 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.35 ∧ 3.325 ≤ q ∧ u-(a+q) ∈ Ico (1.9:ℝ) 5.625 ∧
      5.705 ≤ u-a-0.2*q ∧ 5.7 ≤ u-leftSignal T (a+q) := by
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
  have hy := clear_risk hp row hs' hn
  have hv := hh.vCell.2
  unfold floorV at hv
  have h₀ : (k:ℝ) ≤ 34 := by exact_mod_cast (show k ≤ 34 by omega)
  have hg := Tight.rise_again hp row hs' hn
  obtain ⟨_,hq',hd,_,_⟩ := stride_candidate ht hp hk hi ha ho hq hu hc
  refine ⟨by linarith only [hv,h₀],hq',hd,?_,?_⟩
  · unfold spanGap at hg
    have hx : (j:ℝ)+1141 ≤ 5*i := by exact_mod_cast (show j+1141 ≤ 5*i by omega)
    have hD := hh.dCell.1
    have hl := hh.qCell.1
    unfold floorD node at hD
    unfold node at hl
    linarith only [hD,hl,hx]
  have he' := (gap_valid hh hq (show u-a=u-(a+q)+q by ring) hc.gap).1
  have hg' := (span_lower hh.signal.1 hh.offset.2).trans he'
  have h₁ : (1140:ℝ) ≤ spanGap i j := by exact_mod_cast hg
  linarith only [hg',h₁]

def clearKey (next : Bool) (s b i j k : ℕ) : Prop :=
  narrowKey next s b i j k ∧ (93 ≤ s → next = false → k < 35 ∧ 1140 ≤ spanGap i j)

instance (next : Bool) (s b i j k : ℕ) : Decidable (clearKey next s b i j k) := by
  unfold clearKey
  infer_instance

def ClearGrid (p : Parameters) (next : Bool) : Prop :=
  ∀ (s : Fin 124) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 160),
    clearKey next s b i j k → ¬ check p next s b i j k

theorem remaining_iff_clear (hp : p.σ=5) : Remaining p next ↔ ClearGrid p next := by
  rw [remaining_iff_narrow hp]
  constructor
  · exact fun h s b i j k h₀ => h s b i j k h₀.1
  intro h s b i j k h₀ he
  refine h s b i j k ⟨h₀,?_⟩ he
  intro hs hx
  subst next
  obtain ⟨_,_,hn⟩ := Settle.restore he
  have hc := pack h₀.1.1.1.1.1.1.1.1.1.2.1
  exact ⟨clear_risk hp hc hs hn,Tight.rise_again hp hc hs hn⟩
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewRapidHighFinalLift -/
section
/-! The lower pressure rises in the smaller risk interval. -/
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight
set_option maxHeartbeats 30000000
set_option maxRecDepth 38000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem p94_507_finalLift133 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 133 ≤ j) (hh : j ≤ 139) (hg : 1000 ≤ spanGap i j) (hu : spanGap i j < 1160)
    (hk : k < 30) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=78) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg hu
  by_cases h253 : i ≤ 253
  · exact coarse (K:=30) (l:=227) (u:=253) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)
  exact coarse (K:=30) (l:=254) (u:=259) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)

private theorem p94_507_finalLift140 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 140 ≤ j) (hh : j ≤ 154) (hg : 1000 ≤ spanGap i j) (hu : spanGap i j < 1160)
    (hk : k < 30) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=81) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg hu
  by_cases h256 : i ≤ 256
  · exact coarse (K:=30) (l:=229) (u:=256) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)
  exact coarse (K:=30) (l:=257) (u:=262) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)

private theorem p94_507_finalLift155 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 155 ≤ j) (hh : j ≤ 179) (hg : 1000 ≤ spanGap i j) (hu : spanGap i j < 1160)
    (hk : k < 30) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=86) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg hu
  by_cases h261 : i ≤ 261
  · exact coarse (K:=30) (l:=232) (u:=261) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)
  exact coarse (K:=30) (l:=262) (u:=267) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)

private theorem p94_507_finalLift180 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 180 ≤ j) (hh : j ≤ 218) (hg : 1000 ≤ spanGap i j) (hu : spanGap i j < 1160)
    (hk : k < 30) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=95) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg hu
  by_cases h268 : i ≤ 268
  · exact coarse (K:=30) (l:=237) (u:=268) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)
  exact coarse (K:=30) (l:=269) (u:=275) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)

theorem rise_last (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hk : k < 30) (hn : Necessary p false s i j k m L β ξ c y w) : 1160 ≤ spanGap i j := by
  by_contra! hu
  obtain ⟨hj,hg,_⟩ := Screen.lower_bound hp hc hs hn
  by_cases h139 : j ≤ 139
  · exact p94_507_finalLift133 hp hc hs (by omega) h139 hg hu hk hn
  by_cases h154 : j ≤ 154
  · exact p94_507_finalLift140 hp hc hs (by omega) h154 hg hu hk hn
  by_cases h179 : j ≤ 179
  · exact p94_507_finalLift155 hp hc hs (by omega) h179 hg hu hk hn
  by_cases h218 : j ≤ 218
  · exact p94_507_finalLift180 hp hc hs (by omega) h218 hg hu hk hn
  have hd := Screen.first_stride hp hc hs hn
  unfold spanGap at hu
  omega

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end

/- V14EarlyMean -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Early
open Parameters Local Local.Low TableBound Trace Packet Central Saving
set_option maxHeartbeats 6900000
set_option maxRecDepth 27000
set_option Elab.async false
variable {p : Parameters} {n m d k : ℕ} {b : Band} {x y lo hi u v : ℝ}

def envelope (b : Band) (x : ℝ) :=
  0.0008*x+quad b*rightPiece 0 x+(slack b+0.000025)+0.10*rightPiece 8 x

theorem whole (p : Parameters) (b : Band) (r : ℝ) :
    Integrable (fun x => envelope b (x-r)) p.source :=
  (((((Second.id_int p).sub (integrable_const r)).const_mul _).add
    ((right_integrable p r 0).const_mul _)).add (integrable_const _)).add
    ((right_integrable p r 8).const_mul _)

theorem chord_quad (hl : lo < hi) (a c t : ℝ) :
    Saving.chord lo hi (a*lo+c*lo^2+t) (a*hi+c*hi^2+t) x =
      a*x+c*(x^2+(x-lo)*(hi-x))+t := by
  unfold Saving.chord
  have hn := (sub_pos.mpr hl).ne'
  field_simp
  ring

theorem point (hb : Paid b) (he : lo ≤ x) (hf : x ≤ hi)
    (hs : hi ≤ lo+0.05) (hl : lo < hi) (hx : 0 ≤ x)
    (hu : u ≤ top b lo) (hv : v ≤ top b hi) :
    Saving.chord lo hi u v x ≤ envelope b x := by
  have ht : rightPiece 8.05 hi ≤ rightPiece 8 x := by
    apply pow_le_pow_left₀ (le_max_right _ _) (max_le_max _ le_rfl)
    linarith only [he,hs]
  have hd := (rightUp 8.05 hl.le).trans ht
  have hz : 0 ≤ rightPiece 8 x := sq_nonneg _
  let t := slack b+0.10*rightPiece 8 x
  have h₁ : u ≤ 0.0008*lo+quad b*lo^2+t := by
    unfold top at hu;unfold t;linarith only [hu,hd,hz]
  have h₂ : v ≤ 0.0008*hi+quad b*hi^2+t := by
    unfold top at hv;unfold t;linarith only [hv,ht,hz]
  have h₃ : Saving.chord lo hi u v x ≤
      Saving.chord lo hi (0.0008*lo+quad b*lo^2+t) (0.0008*hi+quad b*hi^2+t) x :=
    add_le_add
     (mul_le_mul_of_nonneg_left h₁ (div_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hl.le)))
     (mul_le_mul_of_nonneg_left h₂ (div_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hl.le)))
  rw [chord_quad hl] at h₃
  have h₄ : (x-lo)*(hi-x) ≤ 0.000625 := by
    linarith only [sq_nonneg (x-lo-0.025),mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hs)]
  have hq : quad b ≤ 0.04 := by
    have hw := Nat.cast_le (α:=ℝ) |>.mpr hb.2.2.1
    push_cast at hw
    unfold quad
    linarith only [hw]
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ quad b by unfold quad;positivity)
  rw [envelope,show rightPiece 0 x=x^2 by rw [rightPiece,sub_zero,max_eq_left hx]]
  unfold t at h₃
  linarith only [h₅,hq,h₃]

theorem sum_upper (hp : p.σ=5) (hb : Paid b) (hd : b.L ≤ d) (hd' : 2 ≤ d) (hk : k < b.K)
    (next : Bool) (r : ℝ) (n : ℕ) :
    Saving.hats p r (savedCeil next (((k:ℝ)+1)/100) ((d:ℝ)/40) (costs b)) n +
      (∫ x in Ioi (r+Saving.knot n), envelope b (x-r) ∂p.source) ≤
      ∫ x in Ioi r, envelope b (x-r) ∂p.source := by
  induction n with
  | zero => simp [Saving.hats,Saving.knot]
  | succ n ih =>
    have hl := Second.rise n
    obtain ⟨hc,he⟩ := Saving.hat_integral hp r
      (savedCeil next (((k:ℝ)+1)/100) ((d:ℝ)/40) (costs b) n)
      (savedCeil next (((k:ℝ)+1)/100) ((d:ℝ)/40) (costs b) (n+1)) hl.le
    have hh := whole p b r
    rw [Saving.split_tail hh (show r+Saving.knot n ≤ r+Saving.knot (n+1) by linarith only [hl])] at ih
    rw [Saving.hats,Finset.sum_range_succ,add_assoc,←he]
    refine le_trans (add_le_add le_rfl (add_le_add ?_ le_rfl)) ih
    apply setIntegral_mono_on hc.integrableOn hh.integrableOn measurableSet_Ioc
    intro x hx
    have hz : 0 ≤ Saving.knot n := by unfold Saving.knot;positivity
    exact point hb (by linarith only [hx.1]) (by linarith only [hx.2])
      (Second.span n) hl (by linarith only [hx.1,hz])
      (knot_bound hb hd hd' hk next _) (knot_bound hb hd hd' hk next _)

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Early
end
end

/- V14EarlyTail -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Early
open Parameters Local Local.Low TableBound Trace Packet Central Saving
set_option maxHeartbeats 7200000
set_option maxRecDepth 25000
set_option Elab.async false
variable {p : Parameters} {d k : ℕ} {b : Band} {x V : ℝ}

theorem tail_point (hq : 2000 ≤ b.Q) (hv : V ≤ 0.35) (hx : 16 ≤ x) :
    V+0.04*x^2 ≤ envelope b x := by
  have hl : 0.02 ≤ quad b := by
    have hp := Nat.cast_le (α:=ℝ) |>.mpr hq
    push_cast at hp
    unfold quad
    linarith only [hp]
  have hw := pow_le_pow_left₀ (by norm_num) hx 2
  have hh : x/2 ≤ max (x-8) 0 := le_max_of_le_left (by linarith only [hx])
  have hp := pow_le_pow_left₀ (by linarith only [hx]) hh 2
  rw [envelope,show rightPiece 0 x=x^2 by rw [rightPiece,sub_zero,max_eq_left (by linarith only [hx])]]
  unfold rightPiece
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg x),hp,hw,hv,hx,
    show 0 ≤ slack b by unfold slack;positivity]

theorem mean (hp : p.σ=5) (b : Band) (r : ℝ) :
    (∫ x in Ioi r, envelope b (x-r) ∂p.source)/tail p r =
      0.0008*(Calc.rate p r-r)+quad b*rightEffort p r 0+(slack b+0.000025)+
        0.10*rightEffort p r 8 := by
  have he := trial_right hp r (le_refl (0:ℝ))
  have ht := trial_right hp r (by norm_num : (0:ℝ) ≤ 8)
  rw [conditional_formula] at ht he
  change (∫ x in Ioi r, rightPiece 0 (x-r) ∂p.source)/tail p r = rightEffort p r 0 at he
  change (∫ x in Ioi r, rightPiece 8 (x-r) ∂p.source)/tail p r = rightEffort p r 8 at ht
  have ha : Integrable (fun x => 0.0008*(x-r)) p.source :=
    ((Second.id_int p).sub (integrable_const r)).const_mul _
  have hb := (right_integrable p r 0).const_mul (quad b)
  have hc := integrable_const (μ:=p.source) (slack b+0.000025)
  have hd := (right_integrable p r 8).const_mul (0.10:ℝ)
  have hab : Integrable (fun x => 0.0008*(x-r)+quad b*rightPiece 0 (x-r)) p.source :=
    ha.add hb
  have habc : Integrable (fun x => 0.0008*(x-r)+quad b*rightPiece 0 (x-r)+(slack b+0.000025)) p.source :=
    hab.add hc
  unfold envelope
  rw [integral_add habc.integrableOn hd.integrableOn,
    integral_add hab.integrableOn hc.integrableOn,
    integral_add ha.integrableOn hb.integrableOn,integral_const_mul,integral_const_mul,
    integral_const_mul,setIntegral_const,smul_eq_mul,add_div,add_div,add_div,
    mul_div_assoc (0.0008:ℝ),mul_div_assoc (quad b),mul_div_assoc (0.10:ℝ),he,ht,
    Second.moment hp,Second.late,div_self (tpos p r).ne',mul_one]
  change 0.0008*(Calc.rate p r-r)+quad b*rightEffort p r 0+tail p r*(slack b+0.000025)/tail p r+
        0.10*rightEffort p r 8 = _
  rw [mul_div_cancel_left₀ _ (tpos p r).ne']

theorem average (hp : p.σ=5) (hb : Paid b) (hq : 2000 ≤ b.Q) (hd : b.L ≤ d)
    (hd' : 2 ≤ d) (hk : k < b.K) (next : Bool) (r : ℝ) :
    Saving.Aupper p r (((k:ℝ)+1)/100) (savedCeil next (((k:ℝ)+1)/100) ((d:ℝ)/40) (costs b)) ≤
      0.0008*(Calc.rate p r-r)+quad b*rightEffort p r 0+(slack b+0.000025)+
        0.10*rightEffort p r 8 := by
  have hh := sum_upper hp hb hd hd' hk next r 320
  rw [show Saving.knot 320 = 16 by norm_num [Saving.knot]] at hh
  have hv : ((k:ℝ)+1)/100 ≤ 0.35 := by
    have ht : (k:ℝ) ≤ 34 := by exact_mod_cast (show k ≤ 34 from by have := hb.1;omega)
    linarith only [ht]
  obtain ⟨hi,he⟩ := after_integral hp r (((k:ℝ)+1)/100)
  have hz : after p r (((k:ℝ)+1)/100) ≤ ∫ x in Ioi (r+16), envelope b (x-r) ∂p.source := by
    rw [←he]
    apply setIntegral_mono_on hi.integrableOn (whole p b r).integrableOn measurableSet_Ioi
    intro x hx
    exact tail_point hq hv (by linarith only [mem_Ioi.mp hx])
  unfold Saving.Aupper
  exact (div_le_div_of_nonneg_right ((add_le_add le_rfl hz).trans hh) (tpos p r).le).trans
    (mean hp b r).le

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Early
end
end

/- V14NewRapidHighTier -/
section
/-! Rectangular gain tests for first pass, valid on the full first-grid range. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid.FirstGrid
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price
open Calc (pt)
open Calc.RayCap (thousand round_up)
set_option maxHeartbeats 24000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {q : Quote} {p : Parameters} {s i j k K r R d D u h C E : ℕ} {b : Early.Band}
variable {m L β ξ c y w : ℝ}

def firstCost (r : ℕ) := thousand (Calc.charge r r)+1
def lastCost (r : ℕ) := thousand (Calc.charge r (r+8000))+1

def Strict (b : Early.Band) (q : Quote) (k r d u h C E : ℕ) : Prop :=
  1000000*k*q.l + 100000000*q.p +
    Saving.Hard.Price.scale*(200*q.j*(d+r+300)+2500*q.j^2+80*u+
      b.Q*E+(b.B+9)/10+2500+10000*C) <
  1000000*k*Saving.Hard.Price.scale + Saving.Hard.Price.scale*(200*q.j*h)

def Region (b : Early.Band) (q : Quote) (K r R D : ℕ) : Prop :=
  35 ≤ q.m ∧ 0 < r ∧ 2000 ≤ b.Q ∧
  Strict b q K R (25*D) (leftRate r) (rightRate R) (lastCost r) (firstCost r)

instance (b : Early.Band) (q : Quote) (K r R D : ℕ) : Decidable (Region b q K r R D) := by
  unfold Region Strict
  infer_instance

private theorem p94_510_pt_mono {a b : ℕ} (h : a ≤ b) : pt a ≤ pt b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem first_cost (hp : p.σ=5) (hr : 0 < r) :
    rightEffort p (pt r) 0 ≤ pt (firstCost r) :=
  (Calc.charge_upper hp hr le_rfl (add_zero (pt r))).trans (round_up _).le

theorem scalar (hm : Strict b q k r d u h C E) :
    0 < (1-asDyadic q.l)*floorV k-asDyadic q.p-
      0.08*((q.j:ℝ)/40)*(pt d+0.025-(pt h-pt (r+275)))-
      0.04*((q.j:ℝ)/40)^2-
      (0.0008*pt u+Early.quad b*pt E+(Early.slack b+0.000025)+0.10*pt C) := by
  have hn := Nat.cast_lt (α:=ℝ) |>.mpr hm
  have hx := Nat.cast_le (α:=ℝ) |>.mpr (show b.B ≤ 10*((b.B+9)/10) by omega)
  unfold asDyadic floorV pt Early.slack Early.quad
  norm_num [Saving.Hard.Price.scale] at hn
  push_cast at hx ⊢
  linarith only [hn,hx]

theorem last_cost (hp : p.σ=5) (hr : 0 < r) :
    rightEffort p (pt r) 8 ≤ pt (lastCost r) :=
  (Calc.charge_upper hp hr (Nat.le_add_right r 8000)
    (show pt r+8=pt (r+8000) by unfold pt;push_cast;ring)).trans (round_up _).le

theorem uniform (hp : p.σ=5) (hr : 0 < r) (hR : r ≤ R)
    (hb : Early.Paid b) (hq : 2000 ≤ b.Q) (hd : b.L ≤ d) (hd' : 2 ≤ d) (hk : k < b.K) :
    Saving.Aupper p (pt R) (((k:ℝ)+1)/100) (savedCeil false (((k:ℝ)+1)/100)
      ((d:ℝ)/40) (Early.costs b)) ≤
      0.0008*pt (leftRate r)+Early.quad b*pt (firstCost r)+(Early.slack b+0.000025)+
        0.10*pt (lastCost r) := by
  have hy := (mean_order hp (p94_510_pt_mono hR)).trans (rate_left hp hr)
  have he := (price_order hp (p94_510_pt_mono hR) le_rfl le_rfl).trans (first_cost hp hr)
  have hx := (price_order hp (p94_510_pt_mono hR) (by norm_num : (0:ℝ) ≤ 8) le_rfl).trans
    (last_cost hp hr)
  exact (Early.average hp hb hq hd hd' hk false (pt R)).trans
    (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hy (by norm_num))
      (mul_le_mul_of_nonneg_left he (by unfold Early.quad;positivity)))
      le_rfl) (mul_le_mul_of_nonneg_left hx (by norm_num)))

theorem reject (hp : p.σ=5) (hb : Early.Paid b) (hq : Good q) (h : Region b q K r R D)
    (hg : 20*q.m ≤ FineGate.Force.spanGap i j) (hij : j+2 ≤ i) (hi : i ≤ 416)
    (hr₁ : r ≤ radius s j) (hr₂ : radius s j ≤ R)
    (hlo : b.L ≤ i-j) (hhi : i-j ≤ D)
    (hk₁ : K ≤ k) (hk : k ≤ q.k) (hpr : k < b.K) :
    ¬Necessary p false s i j k m L β ξ c y w := by
  intro hn
  obtain ⟨hm,hr₀,hc,ht⟩ := h
  have hij' : j ≤ i := by omega
  obtain ⟨_,hi',_,_,hj',_⟩ := hn.indices
  have hg' : (q.m:ℝ)/10 ≤ gapFloor i j := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hg
    push_cast at hx
    apply le_trans _ (FineGate.Force.span_lower hi' hj')
    linarith only [hx]
  have h₁ : 3.5 ≤ gapFloor i j := by
    have hx : (35:ℝ) ≤ q.m := by exact_mod_cast hm
    linarith only [hx,hg']
  have h₂ : gapFloor i j ≤ 10.4 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    have hy : 0 ≤ slopeEdge j := by unfold slopeEdge Saving.Near.rate;split <;> norm_num
    have hz := mul_nonneg hy (show 0 ≤ node j+0.025 by unfold node;positivity)
    unfold gapFloor
    have hi'' : node i ≤ 10.4 := by unfold node;linarith only [hx]
    linarith only [hz,hi'']
  have h₃ : floorV k+0.01 ≤ ((q.k:ℝ)+1)/100 := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hk
    unfold floorV
    linarith only [hx]
  have h₅ : false = true → floorV k+0.01 ≤ 0.35 := by simp
  have hd₁ : 0 ≤ floorD i j := by
    unfold floorD node
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij') (by norm_num))
  have hd₂ : floorD i j+0.025 ≤ 32 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    unfold floorD node
    linarith only [hx,Nat.cast_nonneg (α:=ℝ) j]
  have hd : floorD i j = ((i-j:ℕ):ℝ)/40 := by
    unfold floorD node
    rw [Nat.cast_sub hij']
    ring
  have he : ((i-j:ℕ):ℝ)/40 = pt (width i j) := by
    unfold pt width
    push_cast
    ring
  have hf : floorV k+0.01 = ((k:ℝ)+1)/100 := by unfold floorV;ring
  have hr : centerLo s+node j=pt (radius s j) := by
    unfold centerLo node pt radius
    push_cast
    ring
  have hr' : centerHi s+(node j+0.025)=pt (radius s j+275) := by
    unfold centerHi centerLo node pt radius
    push_cast
    ring
  obtain ⟨ht₁,ht₂,hb₁,hb₂,hb₃⟩ := allowed hq
  obtain ⟨H,W,hh₁,hh₂,hpay⟩ := paid hq hg' h₃
  have hs := hn.saving hd₁ hd₂ h₅
  rw [hd,hf] at hs
  rw [hf] at hh₂
  have hlim := (hs _ (Early.valid hb hlo hpr false _)).2 h₁ h₂ _ _
    ht₁ ht₂ hb₁ hb₂ hb₃ H W hh₁ hh₂
  rw [hr,hr'] at hlim
  have hav := uniform hp hr₀ hr₁ hb hc hlo (by omega) hpr
  rw [he] at hav hlim
  have hu := mean_order hp (p94_510_pt_mono (Nat.add_le_add_right hr₂ 275))
  have hs' := sub_le_sub_left (rate_right hp R) 0
  have hd₃ : pt (width i j) ≤ pt (25*D) := p94_510_pt_mono (Nat.mul_le_mul_left 25 hhi)
  have hm₁ : pt (width i j)+0.025-(Calc.rate p (pt (radius s j+275))-pt (radius s j+275)) ≤
      pt (25*D)+0.025-(pt (rightRate R)-pt (R+275)) := by
    linarith only [hd₃,hu,hs']
  have ho := mul_le_mul_of_nonneg_left hm₁
    (show 0 ≤ 0.08*((q.j:ℝ)/40) by positivity)
  have hv := mul_le_mul_of_nonneg_left
    (show floorV K ≤ floorV k from div_le_div_of_nonneg_right (Nat.cast_le.mpr hk₁) (by norm_num))
    (sub_nonneg.mpr hb₃)
  unfold Calc.rate at ho
  linarith only [hlim,hav,ho,hpay,hv,scalar ht]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid.FirstGrid
end
end

/- V14NewRapidHighTierPaid -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid.FirstGrid
set_option maxHeartbeats 45000000
set_option maxRecDepth 38000
set_option Elab.async false

def band30 : Early.Band := ⟨76,30,4000,4000,5120001⟩
theorem paid30 : Early.Paid band30 := by decide +kernel

def band32 : Early.Band := ⟨76,32,4000,4000,25120001⟩
theorem paid32 : Early.Paid band32 := by decide +kernel

def band34 : Early.Band := ⟨76,34,4000,4000,45120001⟩
theorem paid34 : Early.Paid band34 := by decide +kernel

def band35 : Early.Band := ⟨76,35,4000,4000,55120001⟩
theorem paid35 : Early.Paid band35 := by decide +kernel

def band91 : Early.Band := ⟨91,35,4075,3927,0⟩
theorem paid91 : Early.Paid band91 := by decide +kernel

def band115 : Early.Band := ⟨115,35,6325,2530,186080⟩
theorem paid115 : Early.Paid band115 := by decide +kernel

def band160 : Early.Band := ⟨160,35,7450,2148,314597⟩
theorem paid160 : Early.Paid band160 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid.FirstGrid
end

/- V14NewRapidHigh589Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High589
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_517_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High589
end

/- V14NewRapidHigh639Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High639
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_523_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High639
end

/- V14NewRapidHigh709Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High709
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_529_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High709
end
