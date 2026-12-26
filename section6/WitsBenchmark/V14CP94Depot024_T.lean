/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP94Depot023_T
public import WitsBenchmark.BP_V14CP94Depot007_M

@[expose] public section

/- V14NewRapidHighTaller -/
section
/-! The lower pressure rises in the smaller risk interval. -/
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight
set_option maxHeartbeats 30000000
set_option maxRecDepth 38000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem p94_437_below133 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 133 ≤ j) (hh : j ≤ 134) (hg : 1000 ≤ spanGap i j) (hu : spanGap i j < 1100)
    (hk : k < 49) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=78) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg hu
  by_cases h242 : i ≤ 242
  · exact coarse (K:=49) (l:=227) (u:=242) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)
  exact coarse (K:=49) (l:=243) (u:=246) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)

private theorem p94_437_below135 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 135 ≤ j) (hh : j ≤ 139) (hg : 1000 ≤ spanGap i j) (hu : spanGap i j < 1100)
    (hk : k < 49) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=79) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg hu
  by_cases h243 : i ≤ 243
  · exact coarse (K:=49) (l:=228) (u:=243) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)
  exact coarse (K:=49) (l:=244) (u:=247) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)

private theorem p94_437_below140 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 140 ≤ j) (hh : j ≤ 147) (hg : 1000 ≤ spanGap i j) (hu : spanGap i j < 1100)
    (hk : k < 49) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=81) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg hu
  by_cases h245 : i ≤ 245
  · exact coarse (K:=49) (l:=229) (u:=245) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)
  exact coarse (K:=49) (l:=246) (u:=249) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)

private theorem p94_437_below148 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 148 ≤ j) (hh : j ≤ 159) (hg : 1000 ≤ spanGap i j) (hu : spanGap i j < 1100)
    (hk : k < 49) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=83) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg hu
  by_cases h247 : i ≤ 247
  · exact coarse (K:=49) (l:=230) (u:=247) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)
  exact coarse (K:=49) (l:=248) (u:=251) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)

private theorem p94_437_below160 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 160 ≤ j) (hh : j ≤ 179) (hg : 1000 ≤ spanGap i j) (hu : spanGap i j < 1100)
    (hk : k < 49) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=88) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg hu
  by_cases h251 : i ≤ 251
  · exact coarse (K:=49) (l:=233) (u:=251) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)
  exact coarse (K:=49) (l:=252) (u:=255) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)

private theorem p94_437_below180 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 180 ≤ j) (hh : j ≤ 209) (hg : 1000 ≤ spanGap i j) (hu : spanGap i j < 1100)
    (hk : k < 49) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=95) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg hu
  by_cases h257 : i ≤ 257
  · exact coarse (K:=49) (l:=237) (u:=257) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)
  exact coarse (K:=49) (l:=258) (u:=261) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)

private theorem p94_437_below210 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 210 ≤ j) (hh : j ≤ 229) (hg : 1000 ≤ spanGap i j) (hu : spanGap i j < 1100)
    (hk : k < 49) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=107) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg hu
  exact coarse (K:=49) (l:=243) (u:=265) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)

theorem taller (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : 1100 ≤ spanGap i j := by
  by_contra! hu
  obtain ⟨hj,hg,_⟩ := Screen.lower_bound hp hc hs hn
  have hk := Screen.half_risk hp hc hs hn
  by_cases h134 : j ≤ 134
  · exact p94_437_below133 hp hc hs (by omega) h134 hg hu hk hn
  by_cases h139 : j ≤ 139
  · exact p94_437_below135 hp hc hs (by omega) h139 hg hu hk hn
  by_cases h147 : j ≤ 147
  · exact p94_437_below140 hp hc hs (by omega) h147 hg hu hk hn
  by_cases h159 : j ≤ 159
  · exact p94_437_below148 hp hc hs (by omega) h159 hg hu hk hn
  by_cases h179 : j ≤ 179
  · exact p94_437_below160 hp hc hs (by omega) h179 hg hu hk hn
  by_cases h209 : j ≤ 209
  · exact p94_437_below180 hp hc hs (by omega) h209 hg hu hk hn
  exact p94_437_below210 hp hc hs (by omega) hn.indices.2.2.2.2.1 hg hu hk hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end

/- V14NewRapidHigh550Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High550
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_443_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High550
end

/- V14NewRapidHigh550 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_444_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high550 : Quote := ⟨55,48,24,1567973246265312000,226523627041508836,667,367,66,129344140002308390912⟩
theorem high550_ok : Good high550 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_444_use_entries (q:=high550) (h:=630) (by decide +kernel) Acc.High550.trialOK_here Acc.High550.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewRapidHigh640Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High640
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_450_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High640
end

/- V14NewRapidHigh640 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_451_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high640 : Quote := ⟨64,48,18,1913849697647365888,150049904477297362,625,381,58,183548071677983031296⟩
theorem high640_ok : Good high640 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_451_use_entries (q:=high640) (h:=590) (by decide +kernel) Acc.High640.trialOK_here Acc.High640.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewRapidHighBestBands -/
section
/-! The first round on closed bands of large risk. The only numerical
checks are at rectangle corners, using monotonicity of the tail bounds. -/
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 24000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem p94_452_bestBound550_0 : Band high550 42 36575 47000 0 1050 3501 := by decide +kernel
private theorem p94_452_bestBound550_1 : Band high550 42 36575 47000 1050 2025 2605 := by decide +kernel
private theorem p94_452_bestBound550_2 : Band high550 42 36575 47000 2025 2675 2019 := by decide +kernel
private theorem p94_452_bestBound550_3 : Band high550 42 36575 47000 2675 3000 1731 := by decide +kernel
private theorem p94_452_bestBound550_4 : Band high550 42 37000 47000 3000 3175 1610 := by decide +kernel
private theorem p94_452_bestBound550_5 : Band high550 42 37000 47000 3175 3225 1551 := by decide +kernel
private theorem p94_452_bestBound550_6 : Band high550 42 37000 47000 3225 3250 1535 := by decide +kernel

theorem best550 (hp : p.σ=5) (hr : 36575 ≤ radius s j)
    (hg : 1100 ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hd : i ≤ j+130)
    (hr0 : j+120 < i → 37000 ≤ radius s j)
    (hk : 42 ≤ k) (hu : k < 49) :
    ¬ Necessary p false s i j k m L β ξ c y w := by
  intro hn
  have hs := hn.indices.1
  have hj := hn.indices.2.2.2.2.1
  have hR : radius s j ≤ 47000 := by unfold radius; omega
  have hg' : 20*high550.m ≤ FineGate.Force.spanGap i j := hg
  have hi : i ≤ 416 := by omega
  have hk' : k ≤ high550.k := Nat.le_of_lt_succ hu
  by_cases h0 : i ≤ j+42
  · exact exclude hp high550_ok p94_452_bestBound550_0 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h1 : i ≤ j+81
  · exact exclude hp high550_ok p94_452_bestBound550_1 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h2 : i ≤ j+107
  · exact exclude hp high550_ok p94_452_bestBound550_2 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h3 : i ≤ j+120
  · exact exclude hp high550_ok p94_452_bestBound550_3 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h4 : i ≤ j+127
  · exact exclude hp high550_ok p94_452_bestBound550_4 hg' hij hi (hr0 (by omega)) hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h5 : i ≤ j+129
  · exact exclude hp high550_ok p94_452_bestBound550_5 hg' hij hi (hr0 (by omega)) hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  exact exclude hp high550_ok p94_452_bestBound550_6 hg' hij hi (hr0 (by omega)) hR
    (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn

private theorem p94_452_bestBound640_0 : Band high640 42 36575 47000 0 1000 3501 := by decide +kernel
private theorem p94_452_bestBound640_1 : Band high640 42 36575 47000 1000 2250 2641 := by decide +kernel
private theorem p94_452_bestBound640_2 : Band high640 42 36575 47000 2250 3350 1911 := by decide +kernel
private theorem p94_452_bestBound640_3 : Band high640 42 36575 47000 3350 3950 1495 := by decide +kernel
private theorem p94_452_bestBound640_4 : Band high640 42 36575 47000 3950 4000 1328 := by decide +kernel
private theorem p94_452_bestBound640_5 : Band high640 42 37500 47000 4000 4275 1316 := by decide +kernel
private theorem p94_452_bestBound640_6 : Band high640 42 37500 47000 4275 4375 1251 := by decide +kernel

theorem best640 (hp : p.σ=5) (hr : 36575 ≤ radius s j)
    (hg : 1280 ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hd : i ≤ j+175)
    (hr0 : j+160 < i → 37500 ≤ radius s j)
    (hk : 42 ≤ k) (hu : k < 49) :
    ¬ Necessary p false s i j k m L β ξ c y w := by
  intro hn
  have hs := hn.indices.1
  have hj := hn.indices.2.2.2.2.1
  have hR : radius s j ≤ 47000 := by unfold radius; omega
  have hg' : 20*high640.m ≤ FineGate.Force.spanGap i j := hg
  have hi : i ≤ 416 := by omega
  have hk' : k ≤ high640.k := Nat.le_of_lt_succ hu
  by_cases h0 : i ≤ j+40
  · exact exclude hp high640_ok p94_452_bestBound640_0 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h1 : i ≤ j+90
  · exact exclude hp high640_ok p94_452_bestBound640_1 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h2 : i ≤ j+134
  · exact exclude hp high640_ok p94_452_bestBound640_2 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h3 : i ≤ j+158
  · exact exclude hp high640_ok p94_452_bestBound640_3 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h4 : i ≤ j+160
  · exact exclude hp high640_ok p94_452_bestBound640_4 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h5 : i ≤ j+171
  · exact exclude hp high640_ok p94_452_bestBound640_5 hg' hij hi (hr0 (by omega)) hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  exact exclude hp high640_ok p94_452_bestBound640_6 hg' hij hi (hr0 (by omega)) hR
    (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
open Wits.Gaussian.V14.Geo.OuterTrial.Gain
end

/- V14NewRapidHighBestResult -/
section
/-! The first-round risk index is at most 41 in the last 31 centers. -/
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

private theorem p94_453_best_distance (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hk : 42 ≤ k) (hn : Necessary p false s i j k m L β ξ c y w) : i ≤ j+175 := by
  by_contra! hi
  have hd : 176 ≤ base i j := by unfold base; omega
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

private theorem p94_453_best_small {t d h K : ℕ}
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



private theorem p94_453_offset_jump {u d : ℕ} (hk : 42 ≤ k) (hd : j+d < i)
    (he : 8800+u*u ≤ 400*42+(d+1)*(d+1)) (hn : Necessary p false s i j k m L β ξ c y w) :
    u ≤ j := by
  by_contra! hj
  have hl := Nat.mul_le_mul (show j+1 ≤ u by omega) (show j+1 ≤ u by omega)
  have hd' : d+1 ≤ base i j := by unfold base; omega
  have hb := Nat.mul_le_mul hd' hd'
  have hr := risk_max s j
  have hx := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  omega

theorem best_risk (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 42 := by
  by_contra! hk
  obtain ⟨hj,_,hd⟩ := lower_bound hp hc hs hn
  have hu := half_risk hp hc hs hn
  have hr : 36575 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius; omega
  rcases le_or_gt 1280 (spanGap i j) with hl|hl
  · have hr' : j+160 < i → 37500 ≤ Gain.Rapid.radius s j := by
      intro h
      have he := p94_453_offset_jump (u:=170) hk h (by decide) hn
      unfold Gain.Rapid.radius
      omega
    exact best640 hp hr hl (by omega) (p94_453_best_distance hp hc hs hk hn) hr' hk hu hn
  have he : i ≤ j+130 := p94_453_best_small (h:=157) hn hl hk (by decide) (by decide)
  have hr' : j+120 < i → 37000 ≤ Gain.Rapid.radius s j := by
    intro h
    have he' := p94_453_offset_jump (u:=150) hk h (by decide) hn
    unfold Gain.Rapid.radius
    omega
  exact best550 hp hr (Tight.taller hp hc hs hn) (by omega) he hr' hk hu hn

theorem best_candidate (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Ioc (33.25:ℝ) 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.42 ∧ 3.325 ≤ q ∧ u-(a+q) ∈ Ico (1.9:ℝ) 5.625 ∧
      5.505 ≤ u-a-0.2*q ∧ 5.5 ≤ u-leftSignal T (a+q) := by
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
  have hy := best_risk hp row hs' hn
  have hv := hh.vCell.2
  unfold floorV at hv
  have h₀ : (k:ℝ) ≤ 41 := by exact_mod_cast (show k ≤ 41 by omega)
  have hg := Tight.taller hp row hs' hn
  obtain ⟨_,hq',hd,_,_⟩ := stride_candidate ht hp hk hi ha ho hq hu hc
  refine ⟨by linarith only [hv,h₀],hq',hd,?_,?_⟩
  · unfold spanGap at hg
    have hx : (j:ℝ)+1101 ≤ 5*i := by exact_mod_cast (show j+1101 ≤ 5*i by omega)
    have hD := hh.dCell.1
    have hl := hh.qCell.1
    unfold floorD node at hD
    unfold node at hl
    linarith only [hD,hl,hx]
  have he' := (gap_valid hh hq (show u-a=u-(a+q)+q by ring) hc.gap).1
  have hg' := (span_lower hh.signal.1 hh.offset.2).trans he'
  have h₁ : (1100:ℝ) ≤ spanGap i j := by exact_mod_cast hg
  linarith only [hg',h₁]

def bestKey (next : Bool) (s b i j k : ℕ) : Prop :=
  halfKey next s b i j k ∧ (93 ≤ s → next = false → k < 42 ∧ 1100 ≤ spanGap i j)

instance (next : Bool) (s b i j k : ℕ) : Decidable (bestKey next s b i j k) := by
  unfold bestKey
  infer_instance

def BestGrid (p : Parameters) (next : Bool) : Prop :=
  ∀ (s : Fin 124) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 160),
    bestKey next s b i j k → ¬ check p next s b i j k

theorem remaining_iff_best (hp : p.σ=5) : Remaining p next ↔ BestGrid p next := by
  rw [remaining_iff_half hp]
  constructor
  · exact fun h s b i j k h₀ => h s b i j k h₀.1
  intro h s b i j k h₀ he
  refine h s b i j k ⟨h₀,?_⟩ he
  intro hs hx
  subst next
  obtain ⟨_,_,hn⟩ := Settle.restore he
  have hc := pack h₀.1.1.1.1.1.1.2.1
  exact ⟨best_risk hp hc hs hn,Tight.taller hp hc hs hn⟩
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewRapidHighClosely -/
section
/-! The lower pressure rises in the smaller risk interval. -/
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight
set_option maxHeartbeats 30000000
set_option maxRecDepth 38000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem p94_454_shorter133 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 133 ≤ j) (hh : j ≤ 134) (hg : 1000 ≤ spanGap i j) (hu : spanGap i j < 1120)
    (hk : k < 42) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=78) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg hu
  by_cases h246 : i ≤ 246
  · exact coarse (K:=42) (l:=227) (u:=246) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)
  exact coarse (K:=42) (l:=247) (u:=250) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)

private theorem p94_454_shorter135 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 135 ≤ j) (hh : j ≤ 139) (hg : 1000 ≤ spanGap i j) (hu : spanGap i j < 1120)
    (hk : k < 42) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=79) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg hu
  by_cases h247 : i ≤ 247
  · exact coarse (K:=42) (l:=228) (u:=247) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)
  exact coarse (K:=42) (l:=248) (u:=251) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)

private theorem p94_454_shorter140 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 140 ≤ j) (hh : j ≤ 149) (hg : 1000 ≤ spanGap i j) (hu : spanGap i j < 1120)
    (hk : k < 42) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=81) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg hu
  by_cases h248 : i ≤ 248
  · exact coarse (K:=42) (l:=229) (u:=248) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)
  exact coarse (K:=42) (l:=249) (u:=253) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)

private theorem p94_454_shorter150 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 150 ≤ j) (hh : j ≤ 164) (hg : 1000 ≤ spanGap i j) (hu : spanGap i j < 1120)
    (hk : k < 42) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=84) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg hu
  by_cases h251 : i ≤ 251
  · exact coarse (K:=42) (l:=231) (u:=251) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)
  exact coarse (K:=42) (l:=252) (u:=256) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)

private theorem p94_454_shorter165 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 165 ≤ j) (hh : j ≤ 186) (hg : 1000 ≤ spanGap i j) (hu : spanGap i j < 1120)
    (hk : k < 42) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=90) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg hu
  by_cases h256 : i ≤ 256
  · exact coarse (K:=42) (l:=234) (u:=256) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)
  exact coarse (K:=42) (l:=257) (u:=261) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)

theorem rise_more (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : 1120 ≤ spanGap i j := by
  by_contra! hu
  obtain ⟨hj,hg,_⟩ := Screen.lower_bound hp hc hs hn
  have hk := Screen.best_risk hp hc hs hn
  by_cases h134 : j ≤ 134
  · exact p94_454_shorter133 hp hc hs (by omega) h134 hg hu hk hn
  by_cases h139 : j ≤ 139
  · exact p94_454_shorter135 hp hc hs (by omega) h139 hg hu hk hn
  by_cases h149 : j ≤ 149
  · exact p94_454_shorter140 hp hc hs (by omega) h149 hg hu hk hn
  by_cases h164 : j ≤ 164
  · exact p94_454_shorter150 hp hc hs (by omega) h164 hg hu hk hn
  by_cases h186 : j ≤ 186
  · exact p94_454_shorter165 hp hc hs (by omega) h186 hg hu hk hn
  have hd := Screen.first_stride hp hc hs hn
  unfold spanGap at hu
  omega

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end

/- V14NewRapidHigh560Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High560
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_460_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High560
end

/- V14NewRapidHigh560 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_461_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high560 : Quote := ⟨56,41,22,1683265396725996544,180692894338705444,661,352,65,88896840698030030848⟩
theorem high560_ok : Good high560 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_461_use_entries (q:=high560) (h:=625) (by decide +kernel) Acc.High560.trialOK_here Acc.High560.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewRapidHigh650Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High650
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_467_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High650
end

/- V14NewRapidHigh650 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_468_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high650 : Quote := ⟨65,41,16,2029141848108050688,128632527900330064,606,381,55,183548071677983031296⟩
theorem high650_ok : Good high650 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_468_use_entries (q:=high650) (h:=575) (by decide +kernel) Acc.High650.trialOK_here Acc.High650.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewRapidHighCloseBands -/
section
/-! The first round on closed bands of large risk. The only numerical
checks are at rectangle corners, using monotonicity of the tail bounds. -/
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 24000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem p94_469_closeBound560_0 : Band high560 39 36575 47000 0 1000 3241 := by decide +kernel
private theorem p94_469_closeBound560_1 : Band high560 39 36575 47000 1000 2025 2392 := by decide +kernel
private theorem p94_469_closeBound560_2 : Band high560 39 36575 47000 2025 2750 1797 := by decide +kernel
private theorem p94_469_closeBound560_3 : Band high560 39 36575 47000 2750 3125 1501 := by decide +kernel
private theorem p94_469_closeBound560_4 : Band high560 39 37000 47000 3125 3300 1377 := by decide +kernel
private theorem p94_469_closeBound560_5 : Band high560 39 37000 47000 3300 3350 1325 := by decide +kernel

theorem close560 (hp : p.σ=5) (hr : 36575 ≤ radius s j)
    (hg : 1120 ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hd : i ≤ j+134)
    (hr0 : j+125 < i → 37000 ≤ radius s j)
    (hk : 39 ≤ k) (hu : k < 42) :
    ¬ Necessary p false s i j k m L β ξ c y w := by
  intro hn
  have hs := hn.indices.1
  have hj := hn.indices.2.2.2.2.1
  have hR : radius s j ≤ 47000 := by unfold radius; omega
  have hg' : 20*high560.m ≤ FineGate.Force.spanGap i j := hg
  have hi : i ≤ 416 := by omega
  have hk' : k ≤ high560.k := Nat.le_of_lt_succ hu
  by_cases h0 : i ≤ j+40
  · exact exclude hp high560_ok p94_469_closeBound560_0 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h1 : i ≤ j+81
  · exact exclude hp high560_ok p94_469_closeBound560_1 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h2 : i ≤ j+110
  · exact exclude hp high560_ok p94_469_closeBound560_2 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h3 : i ≤ j+125
  · exact exclude hp high560_ok p94_469_closeBound560_3 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h4 : i ≤ j+132
  · exact exclude hp high560_ok p94_469_closeBound560_4 hg' hij hi (hr0 (by omega)) hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  exact exclude hp high560_ok p94_469_closeBound560_5 hg' hij hi (hr0 (by omega)) hR
    (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn

private theorem p94_469_closeBound650_0 : Band high650 39 36575 47000 0 800 3241 := by decide +kernel
private theorem p94_469_closeBound650_1 : Band high650 39 36575 47000 800 2000 2538 := by decide +kernel
private theorem p94_469_closeBound650_2 : Band high650 39 36575 47000 2000 3200 1808 := by decide +kernel
private theorem p94_469_closeBound650_3 : Band high650 39 36575 47000 3200 3975 1355 := by decide +kernel
private theorem p94_469_closeBound650_4 : Band high650 39 36575 47000 3975 4175 1154 := by decide +kernel
private theorem p94_469_closeBound650_5 : Band high650 39 37500 47000 4175 4425 1110 := by decide +kernel
private theorem p94_469_closeBound650_6 : Band high650 39 37500 47000 4425 4450 1060 := by decide +kernel

theorem close650 (hp : p.σ=5) (hr : 36575 ≤ radius s j)
    (hg : 1300 ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hd : i ≤ j+178)
    (hr0 : j+167 < i → 37500 ≤ radius s j)
    (hk : 39 ≤ k) (hu : k < 42) :
    ¬ Necessary p false s i j k m L β ξ c y w := by
  intro hn
  have hs := hn.indices.1
  have hj := hn.indices.2.2.2.2.1
  have hR : radius s j ≤ 47000 := by unfold radius; omega
  have hg' : 20*high650.m ≤ FineGate.Force.spanGap i j := hg
  have hi : i ≤ 416 := by omega
  have hk' : k ≤ high650.k := Nat.le_of_lt_succ hu
  by_cases h0 : i ≤ j+32
  · exact exclude hp high650_ok p94_469_closeBound650_0 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h1 : i ≤ j+80
  · exact exclude hp high650_ok p94_469_closeBound650_1 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h2 : i ≤ j+128
  · exact exclude hp high650_ok p94_469_closeBound650_2 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h3 : i ≤ j+159
  · exact exclude hp high650_ok p94_469_closeBound650_3 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h4 : i ≤ j+167
  · exact exclude hp high650_ok p94_469_closeBound650_4 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h5 : i ≤ j+177
  · exact exclude hp high650_ok p94_469_closeBound650_5 hg' hij hi (hr0 (by omega)) hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  exact exclude hp high650_ok p94_469_closeBound650_6 hg' hij hi (hr0 (by omega)) hR
    (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
open Wits.Gaussian.V14.Geo.OuterTrial.Gain
end
