/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP94Depot029_T
public import WitsBenchmark.V14CP94Depot027_T
public import WitsBenchmark.V14CP94Depot020_T
public import WitsBenchmark.V14NewRapidHighCharge
public import WitsBenchmark.V14CP94Depot012_T
public import WitsBenchmark.V14EarlyTier
public import WitsBenchmark.V14CP94Depot007_T

@[expose] public section

/- V14NewRapidHighNextLift -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Offset
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}

private theorem p94_622_shortTile2 (hc : RowCode s m L β ξ c)
    (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z) (hb : β ≤ 0.20)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hx : 8800+(h+1)*(h+1) ≤ 400*K+(l-h)*(l-h))
    (hr : K ≤ lowerRisk z l u h)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  have he := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have h₁ : l-h ≤ base i j := by unfold base; omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have h₅ := risk_max s j
  have hk : k < K := by omega
  exact coarse hc hm hz hl hi hu hj (Or.inl hb) hr hk (fromCell hn)



private theorem p94_622_firstPrice2 (hj : j ≤ h) (hi : l ≤ i) (hk : 27 ≤ k)
    (hx : 8800+(h+1)*(h+1) ≤ 400*27+(l-h)*(l-h))
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have h₁ : l-h ≤ base i j := by unfold base; omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have h₅ := risk_max s j
  omega


private theorem p94_622_tile1080_133 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 133 ≤ j) (hh : j ≤ 139) (_hd : 76 ≤ i-j) (_hu : i-j < 126)
    (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : 27 ≤ k) (_he : k < 49)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=74) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at _hg _ht
  by_cases h239 : i ≤ 239
  · exact coarse (K:=49) (l:=227) (u:=239) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) _he (fromCell hn)
  exact p94_622_shortTile2 (l:=240) (u:=243) (K:=46) hc hm (by decide) hb
    (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_622_tile1080_140 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 140 ≤ j) (hh : j ≤ 144) (_hd : 76 ≤ i-j) (_hu : i-j < 126)
    (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : 27 ≤ k) (_he : k < 49)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=77) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at _hg _ht
  by_cases h241 : i ≤ 241
  · exact coarse (K:=49) (l:=229) (u:=241) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) _he (fromCell hn)
  exact coarse (K:=49) (l:=242) (u:=244) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) _he (fromCell hn)

private theorem p94_622_tile1080_145 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 145 ≤ j) (hh : j ≤ 154) (_hd : 76 ≤ i-j) (_hu : i-j < 126)
    (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : 27 ≤ k) (_he : k < 49)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=79) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at _hg _ht
  by_cases h243 : i ≤ 243
  · exact coarse (K:=49) (l:=230) (u:=243) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) _he (fromCell hn)
  exact coarse (K:=49) (l:=244) (u:=246) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) _he (fromCell hn)

private theorem p94_622_tile1080_155 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 155 ≤ j) (hh : j ≤ 169) (_hd : 76 ≤ i-j) (_hu : i-j < 126)
    (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : 27 ≤ k) (_he : k < 49)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=82) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at _hg _ht
  by_cases h246 : i ≤ 246
  · exact coarse (K:=49) (l:=232) (u:=246) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) _he (fromCell hn)
  exact coarse (K:=49) (l:=247) (u:=249) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) _he (fromCell hn)

private theorem p94_622_tile1080_170 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 170 ≤ j) (hh : j ≤ 175) (_hd : 76 ≤ i-j) (_hu : i-j < 126)
    (_hg : 1000 ≤ spanGap i j) (_ht : spanGap i j < 1080) (_hk : 27 ≤ k) (_he : k < 49)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=88) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at _hg _ht
  exact coarse (K:=49) (l:=246) (u:=251) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) _he (fromCell hn)

theorem gap1080 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 133 ≤ j) (hd : 76 ≤ i-j) (hu : i-j < 126) (hg : 1000 ≤ spanGap i j)
    (hk : 27 ≤ k) (he : k < 49) (hn : Necessary p false s i j k m L β ξ c y w) :
    1080 ≤ spanGap i j := by
  by_contra! ht
  have ht' := ht
  by_cases h139 : j ≤ 139
  · exact p94_622_tile1080_133 hp hc hs (by omega) h139 hd hu hg ht' hk he hn
  by_cases h144 : j ≤ 144
  · exact p94_622_tile1080_140 hp hc hs (by omega) h144 hd hu hg ht' hk he hn
  by_cases h154 : j ≤ 154
  · exact p94_622_tile1080_145 hp hc hs (by omega) h154 hd hu hg ht' hk he hn
  by_cases h169 : j ≤ 169
  · exact p94_622_tile1080_155 hp hc hs (by omega) h169 hd hu hg ht' hk he hn
  by_cases h175 : j ≤ 175
  · exact p94_622_tile1080_170 hp hc hs (by omega) h175 hd hu hg ht' hk he hn
  unfold spanGap at ht
  omega

private theorem p94_622_tile1100_133 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 133 ≤ j) (hh : j ≤ 144) (_hd : 76 ≤ i-j) (_hu : i-j < 126)
    (_hg : 1080 ≤ spanGap i j) (_ht : spanGap i j < 1100) (_hk : 27 ≤ k) (_he : k < 39)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=74) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at _hg _ht
  exact coarse (K:=39) (l:=243) (u:=248) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) _he (fromCell hn)

private theorem p94_622_tile1100_145 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 145 ≤ j) (hh : j ≤ 161) (_hd : 76 ≤ i-j) (_hu : i-j < 126)
    (_hg : 1080 ≤ spanGap i j) (_ht : spanGap i j < 1100) (_hk : 27 ≤ k) (_he : k < 39)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=79) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at _hg _ht
  exact coarse (K:=39) (l:=246) (u:=252) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) _he (fromCell hn)

private theorem p94_622_tile1100_162 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 162 ≤ j) (hh : j ≤ 180) (_hd : 76 ≤ i-j) (_hu : i-j < 126)
    (_hg : 1080 ≤ spanGap i j) (_ht : spanGap i j < 1100) (_hk : 27 ≤ k) (_he : k < 39)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=85) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at _hg _ht
  exact coarse (K:=39) (l:=249) (u:=256) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) _he (fromCell hn)

theorem gap1100 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 133 ≤ j) (hd : 76 ≤ i-j) (hu : i-j < 126) (hg : 1080 ≤ spanGap i j)
    (hk : 27 ≤ k) (he : k < 39) (hn : Necessary p false s i j k m L β ξ c y w) :
    1100 ≤ spanGap i j := by
  by_contra! ht
  have ht' := ht
  by_cases h144 : j ≤ 144
  · exact p94_622_tile1100_133 hp hc hs (by omega) h144 hd hu hg ht' hk he hn
  by_cases h161 : j ≤ 161
  · exact p94_622_tile1100_145 hp hc hs (by omega) h161 hd hu hg ht' hk he hn
  by_cases h180 : j ≤ 180
  · exact p94_622_tile1100_162 hp hc hs (by omega) h180 hd hu hg ht' hk he hn
  unfold spanGap at ht
  omega

private theorem p94_622_tile1120_133 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 133 ≤ j) (hh : j ≤ 141) (_hd : 76 ≤ i-j) (_hu : i-j < 126)
    (_hg : 1100 ≤ spanGap i j) (_ht : spanGap i j < 1120) (_hk : 27 ≤ k) (_he : k < 35)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=74) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at _hg _ht
  exact coarse (K:=35) (l:=247) (u:=252) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) _he (fromCell hn)

private theorem p94_622_tile1120_142 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 142 ≤ j) (hh : j ≤ 154) (_hd : 76 ≤ i-j) (_hu : i-j < 126)
    (_hg : 1100 ≤ spanGap i j) (_ht : spanGap i j < 1120) (_hk : 27 ≤ k) (_he : k < 35)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=78) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at _hg _ht
  exact coarse (K:=35) (l:=249) (u:=254) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) _he (fromCell hn)

private theorem p94_622_tile1120_155 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 155 ≤ j) (hh : j ≤ 174) (_hd : 76 ≤ i-j) (_hu : i-j < 126)
    (_hg : 1100 ≤ spanGap i j) (_ht : spanGap i j < 1120) (_hk : 27 ≤ k) (_he : k < 35)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=82) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at _hg _ht
  exact coarse (K:=35) (l:=252) (u:=258) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) _he (fromCell hn)

private theorem p94_622_tile1120_175 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 175 ≤ j) (hh : j ≤ 185) (_hd : 76 ≤ i-j) (_hu : i-j < 126)
    (_hg : 1100 ≤ spanGap i j) (_ht : spanGap i j < 1120) (_hk : 27 ≤ k) (_he : k < 35)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=89) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at _hg _ht
  exact coarse (K:=35) (l:=256) (u:=261) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) _he (fromCell hn)

theorem gap1120 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 133 ≤ j) (hd : 76 ≤ i-j) (hu : i-j < 126) (hg : 1100 ≤ spanGap i j)
    (hk : 27 ≤ k) (he : k < 35) (hn : Necessary p false s i j k m L β ξ c y w) :
    1120 ≤ spanGap i j := by
  by_contra! ht
  have ht' := ht
  by_cases h141 : j ≤ 141
  · exact p94_622_tile1120_133 hp hc hs (by omega) h141 hd hu hg ht' hk he hn
  by_cases h154 : j ≤ 154
  · exact p94_622_tile1120_142 hp hc hs (by omega) h154 hd hu hg ht' hk he hn
  by_cases h174 : j ≤ 174
  · exact p94_622_tile1120_155 hp hc hs (by omega) h174 hd hu hg ht' hk he hn
  by_cases h185 : j ≤ 185
  · exact p94_622_tile1120_175 hp hc hs (by omega) h185 hd hu hg ht' hk he hn
  unfold spanGap at ht
  omega

private theorem p94_622_tile1140_133 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 133 ≤ j) (hh : j ≤ 144) (_hd : 76 ≤ i-j) (_hu : i-j < 126)
    (_hg : 1120 ≤ spanGap i j) (_ht : spanGap i j < 1140) (_hk : 27 ≤ k) (_he : k < 30)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=74) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at _hg _ht
  exact coarse (K:=30) (l:=251) (u:=256) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) _he (fromCell hn)

private theorem p94_622_tile1140_145 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 145 ≤ j) (hh : j ≤ 159) (_hd : 76 ≤ i-j) (_hu : i-j < 126)
    (_hg : 1120 ≤ spanGap i j) (_ht : spanGap i j < 1140) (_hk : 27 ≤ k) (_he : k < 30)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=79) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at _hg _ht
  exact coarse (K:=30) (l:=254) (u:=259) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) _he (fromCell hn)

private theorem p94_622_tile1140_160 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 160 ≤ j) (hh : j ≤ 184) (_hd : 76 ≤ i-j) (_hu : i-j < 126)
    (_hg : 1120 ≤ spanGap i j) (_ht : spanGap i j < 1140) (_hk : 27 ≤ k) (_he : k < 30)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=84) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at _hg _ht
  exact coarse (K:=30) (l:=257) (u:=264) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) _he (fromCell hn)

private theorem p94_622_tile1140_185 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 185 ≤ j) (hh : j ≤ 190) (_hd : 76 ≤ i-j) (_hu : i-j < 126)
    (_hg : 1120 ≤ spanGap i j) (_ht : spanGap i j < 1140) (_hk : 27 ≤ k) (_he : k < 30)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=93) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at _hg _ht
  exact coarse (K:=30) (l:=262) (u:=266) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) _he (fromCell hn)

theorem gap1140 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 133 ≤ j) (hd : 76 ≤ i-j) (hu : i-j < 126) (hg : 1120 ≤ spanGap i j)
    (hk : 27 ≤ k) (he : k < 30) (hn : Necessary p false s i j k m L β ξ c y w) :
    1140 ≤ spanGap i j := by
  by_contra! ht
  have ht' := ht
  by_cases h144 : j ≤ 144
  · exact p94_622_tile1140_133 hp hc hs (by omega) h144 hd hu hg ht' hk he hn
  by_cases h159 : j ≤ 159
  · exact p94_622_tile1140_145 hp hc hs (by omega) h159 hd hu hg ht' hk he hn
  by_cases h184 : j ≤ 184
  · exact p94_622_tile1140_160 hp hc hs (by omega) h184 hd hu hg ht' hk he hn
  by_cases h190 : j ≤ 190
  · exact p94_622_tile1140_185 hp hc hs (by omega) h190 hd hu hg ht' hk he hn
  unfold spanGap at ht
  omega
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Offset
end

/- V14NewRapidHighNextMiddle -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

theorem near_risk (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 87 ≤ s) (hu : s < 93) (hd : 76 ≤ i-j)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 27 := by
  rcases le_or_gt 126 (i-j) with hh|hh
  · exact risk_of_offset hp hc hs hu hh hn
  by_contra! hk
  have ht := hn.indices.2.2.2.2.2
  have hj := Tight.Offset.floor hp hc hs hn.indices.2.2.2.1 hd hh (Nat.zero_le _) hk ht hn
  have hz := hn.indices.2.2.2.2.1
  have hr : 35075 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius; omega
  have hR : Gain.Rapid.radius s j ≤ 39000 := by unfold Gain.Rapid.radius; omega
  have hi : i ≤ 416 := by omega
  have he : k < 105 := by
    by_contra! he
    have h : i-j ≤ 75 := cap hp hc hs hu he (by decide) hn
    omega
  have g₁ := Tight.Offset.gap1000 hp hc hs hj hd hh (Nat.zero_le _) hk ht hn
  rcases le_or_gt 80 k with hv80|hv80
  · exact near80 hp hv80 (by omega) hr hR hi g₁ hd (by omega) hn
  rcases le_or_gt 60 k with hv60|hv60
  · exact near60 hp hv60 (by omega) hr hR hi g₁ hd (by omega) hn
  rcases le_or_gt 49 k with hv49|hv49
  · exact near49 hp hv49 (by omega) hr hR hi g₁ hd (by omega) hn
  have g₂ := Tight.Offset.gap1080 hp hc hs hj hd hh g₁ hk (by omega) hn
  rcases le_or_gt 42 k with hv42|hv42
  · exact near42 hp hv42 (by omega) hr hR hi g₂ hd (by omega) hn
  rcases le_or_gt 39 k with hv39|hv39
  · exact near39 hp hv39 (by omega) hr hR hi g₂ hd (by omega) hn
  have g₃ := Tight.Offset.gap1100 hp hc hs hj hd hh g₂ hk (by omega) hn
  rcases le_or_gt 37 k with hv37|hv37
  · exact near37 hp hv37 (by omega) hr hR hi g₃ hd (by omega) hn
  rcases le_or_gt 35 k with hv35|hv35
  · exact near35 hp hv35 (by omega) hr hR hi g₃ hd (by omega) hn
  have g₄ := Tight.Offset.gap1120 hp hc hs hj hd hh g₃ hk (by omega) hn
  rcases le_or_gt 34 k with hv34|hv34
  · exact near34 hp hv34 (by omega) hr hR hi g₄ hd (by omega) hn
  rcases le_or_gt 32 k with hv32|hv32
  · exact near32 hp hv32 (by omega) hr hR hi g₄ hd (by omega) hn
  rcases le_or_gt 30 k with hv30|hv30
  · exact near30 hp hv30 (by omega) hr hR hi g₄ hd (by omega) hn
  have g₅ := Tight.Offset.gap1140 hp hc hs hj hd hh g₄ hk (by omega) hn
  exact near27 hp hk (by omega) hr hR hi g₅ hd (by omega) hn

theorem active_first (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hd : 76 ≤ i-j) (hm : (j,i,k) ∈ cells s true)
    (hn : Necessary p false s i j k m L β ξ c y w) : TestOne i j k := by
  rcases le_or_gt 93 s with ht|ht
  · exact upper_first hp hc ht hn
  have hk := near_risk hp hc hs ht hd hn
  have hj := first_possible hm
  have hj' : 66 ≤ j := (show 66 ≤ firstJ s by unfold firstJ;split_ifs <;> decide).trans hj
  exact (first_exact i j k).mp (Tight.first hp hc (Or.inl (by omega)) hj' hk hn)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextGain -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
private theorem p94_624_gain60 : Gain.Rapid.Band high51 60 35075 39000 925 1875 3642 := by decide +kernel
private theorem p94_624_gain49 : Gain.Rapid.Band high500 49 35075 39000 925 1875 3057 := by decide +kernel

theorem small_risk (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 87 ≤ s) (hu : s < 93) (hj : 157 ≤ j)
    (hd : j+37 ≤ i) (hd' : i-j < 76) (hg : 1000 ≤ spanGap i j)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 49 := by
  by_contra! hk
  have ht : k < 65 := by
    by_contra! hh
    exact not_le.mpr (retained hp hc hn (by omega) hh).1 hg
  have hh := hn.indices.2.2.2.2.1
  have hr : 35075 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius; omega
  have hR : Gain.Rapid.radius s j ≤ 39000 := by unfold Gain.Rapid.radius; omega
  have hi : i ≤ 416 := by omega
  rcases le_or_gt 60 k with h|h
  · exact Gain.Rapid.exclude hp high51_ok p94_624_gain60 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) h
      (show k ≤ 79 by omega) (by simp) hn
  exact Gain.Rapid.exclude hp high500_ok p94_624_gain49 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 59 by omega) (by simp) hn

theorem small_price (hg : priceGate i j k) (hl : j ≤ i)
    (hd : i < j+76) (hk : k < 49) : j ≤ 178 := by
  by_contra! hj
  have hh : 4*(j:ℤ)^2 < 2000*((k:ℤ)+1)+
      5*(if 0 ≤ (i:ℤ)-j then ((i:ℤ)-j+1)^2 else ((i:ℤ)-j)^2) := hg.2.2
  rw [if_pos (by omega : 0 ≤ (i:ℤ)-j)] at hh
  have hb := pow_le_pow_left₀ (by omega : 0 ≤ (i:ℤ)-j+1)
    (by omega : (i:ℤ)-j+1 ≤ 76) 2
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 179)
    (by omega : (179:ℤ) ≤ j) 2
  have hk' : (k:ℤ)+1 ≤ 49 := by omega
  linarith only [hh,hb,ht,hk']

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextLow -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Offset
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}

private theorem p94_625_anchorTile (hc : RowCode s m L β ξ c)
    (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z) (hb : β ≤ 0.20)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hx : 8800+(h+1)*(h+1) ≤ 400*K+(l-h)*(l-h))
    (hr : K ≤ lowerRisk z l u h)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  have he := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have h₁ : l-h ≤ base i j := by unfold base; omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have h₅ := risk_max s j
  have hk : k < K := by omega
  exact coarse hc hm hz hl hi hu hj (Or.inl hb) hr hk (fromCell hn)


private theorem p94_625_anchorEnd {a : ℕ} (hi : a ≤ i) (hj : j ≤ h)
    (he : 8800+(h+1)^2 ≤ (a-h)^2)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  have hr := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have h₀ := risk_max s j
  have h₁ := Nat.pow_le_pow_left (show a-h ≤ base i j by unfold base;omega) 2
  have h₂ := Nat.pow_le_pow_left (Nat.add_le_add_right hj 1) 2
  simp only [pow_two] at h₁ h₂ he
  omega

private theorem p94_625_block48 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 48 ≤ j) (hh : j ≤ 97)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=46) (n:=0) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  by_cases h106 : i ≤ 106
  · exact p94_625_anchorTile (l:=101) (u:=106) (K:=46) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h137 : i ≤ 137
  · exact p94_625_anchorTile (l:=107) (u:=137) (K:=46) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h177 : i ≤ 177
  · exact p94_625_anchorTile (l:=138) (u:=177) (K:=42) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h208 : i ≤ 208
  · exact p94_625_anchorTile (l:=178) (u:=208) (K:=30) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h235 : i ≤ 235
  · exact p94_625_anchorTile (l:=209) (u:=235) (K:=15) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact p94_625_anchorEnd (a:=236) (by omega) hh (by decide) hn

private theorem p94_625_block98 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 98 ≤ j) (hh : j ≤ 100)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=62) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  by_cases h115 : i ≤ 115
  · exact p94_625_anchorTile (l:=101) (u:=115) (K:=48) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h174 : i ≤ 174
  · exact p94_625_anchorTile (l:=116) (u:=174) (K:=47) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h223 : i ≤ 223
  · exact p94_625_anchorTile (l:=175) (u:=223) (K:=34) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h237 : i ≤ 237
  · exact p94_625_anchorTile (l:=224) (u:=237) (K:=10) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact p94_625_anchorEnd (a:=238) (by omega) hh (by decide) hn

private theorem p94_625_block101 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 101 ≤ j) (hh : j ≤ 119) (_hd : j+5 ≤ i) (_hu : i-j < 76)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=63) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h120 : i ≤ 120
  · exact p94_625_anchorTile (l:=106) (u:=120) (K:=58) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h173 : i ≤ 173
  · exact p94_625_anchorTile (l:=121) (u:=173) (K:=58) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact p94_625_anchorTile (l:=174) (u:=194) (K:=51) hc hm (by decide) hb
    (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_625_block120 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 120 ≤ j) (hh : j ≤ 122) (_hd : j+5 ≤ i) (_hu : i-j < 76)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=70) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h182 : i ≤ 182
  · exact p94_625_anchorTile (l:=125) (u:=182) (K:=60) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact p94_625_anchorTile (l:=183) (u:=197) (K:=51) hc hm (by decide) hb
    (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_625_block123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 150) (_hd : j+10 ≤ i) (_hu : i-j < 76)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=71) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h179 : i ≤ 179
  · exact p94_625_anchorTile (l:=133) (u:=179) (K:=80) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h208 : i ≤ 208
  · exact p94_625_anchorTile (l:=180) (u:=208) (K:=77) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h220 : i ≤ 220
  · exact p94_625_anchorTile (l:=209) (u:=220) (K:=71) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact p94_625_anchorTile (l:=221) (u:=225) (K:=67) hc hm (by decide) hb
    (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_625_block151 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 151 ≤ j) (hh : j ≤ 164) (_hd : j+10 ≤ i) (_hu : i-j < 76)
    (hg : spanGap i j < 1000)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=81) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg
  by_cases h203 : i ≤ 203
  · exact p94_625_anchorTile (l:=161) (u:=203) (K:=91) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h222 : i ≤ 222
  · exact p94_625_anchorTile (l:=204) (u:=222) (K:=87) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h229 : i ≤ 229
  · exact p94_625_anchorTile (l:=223) (u:=229) (K:=82) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact p94_625_anchorTile (l:=230) (u:=232) (K:=80) hc hm (by decide) hb
    (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_625_block165 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 165 ≤ j) (hh : j ≤ 168) (_hd : j+10 ≤ i) (_hu : i-j < 76)
    (hg : spanGap i j < 1000)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=86) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg
  by_cases h214 : i ≤ 214
  · exact p94_625_anchorTile (l:=175) (u:=214) (K:=94) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h230 : i ≤ 230
  · exact p94_625_anchorTile (l:=215) (u:=230) (K:=88) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact p94_625_anchorTile (l:=231) (u:=233) (K:=84) hc hm (by decide) hb
    (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_625_block157 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 157 ≤ j) (hh : j ≤ 175) (_hd : j+37 ≤ i) (_hu : i-j < 76)
    (hg : 1000 ≤ spanGap i j) (hk : k < 49)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=83) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg
  by_cases h247 : i ≤ 247
  · exact coarse (K:=49) (l:=232) (u:=247) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)
  exact coarse (K:=49) (l:=248) (u:=250) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)

private theorem p94_625_block176 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 176 ≤ j) (hh : j ≤ 178) (_hd : j+37 ≤ i) (_hu : i-j < 76)
    (hg : 1000 ≤ spanGap i j) (hk : k < 49)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=90) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg
  exact coarse (K:=49) (l:=236) (u:=253) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)


theorem above100 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : 101 ≤ j := by
  by_contra! hj
  by_cases hh : j ≤ 97
  · exact p94_625_block48 hp hc hs hn.indices.2.2.2.1 hh hn
  exact p94_625_block98 hp hc hs (by omega) (by omega) hn

theorem bottom (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 101 ≤ j) (hh : j ≤ 122) (hd : j+5 ≤ i) (hu : i-j < 76)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h : j ≤ 119
  · exact p94_625_block101 hp hc hs hj h hd hu hn
  exact p94_625_block120 hp hc hs (by omega) hh hd hu hn

theorem central (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 168) (hd : j+10 ≤ i) (hu : i-j < 76)
    (hn : Necessary p false s i j k m L β ξ c y w) : 1000 ≤ spanGap i j := by
  by_contra! hg
  by_cases h₁ : j ≤ 150
  · exact p94_625_block123 hp hc hs hj h₁ hd hu hn
  by_cases h₂ : j ≤ 164
  · exact p94_625_block151 hp hc hs (by omega) h₂ hd hu hg hn
  exact p94_625_block165 hp hc hs (by omega) hh hd hu hg hn

theorem final49 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hj : 157 ≤ j) (hh : j ≤ 178) (hd : j+37 ≤ i) (hu : i-j < 76)
    (hg : 1000 ≤ spanGap i j) (hk : k < 49)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h : j ≤ 175
  · exact p94_625_block157 hp hc hs hj h hd hu hg hk hn
  exact p94_625_block176 hp hc hs (by omega) hh hd hu hg hk hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Offset
end

/- V14NewRapidHighNextFee -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
set_option maxHeartbeats 22000000
set_option maxRecDepth 36000
set_option Elab.async false
variable {p : Parameters} {s j t : ℕ} {m L β ξ c y : ℝ}


theorem near_early_upper (hp : p.σ=5) (hs : 87 ≤ s) (hc : RowCode s m L β ξ c)
    (ht : Early s j) (hy : 0.04*(pt 7100)^2 ≤ y) :
    bill p (centerLo s) (centerHi s) (node j) (node j+0.025) L ξ c <
      coneMean p (centerLo s+node j) y := by
  have hv : b0 (pt (start s+250)) (pt (trialQ j)) 0=pt (trialV s j 0) := by
    unfold b0 pt start trialQ trialV
    rw [Nat.sub_zero]
    push_cast
    ring
  have hq : pt (trialQ j) = node j + 0.025 := by
    unfold pt trialQ node
    push_cast
    ring
  have h := basic_bill hp ht hv
  rw [pt_length,pt_high,pt_start,hq,add_sub_cancel_right] at h
  have hx := h.trans_le (floor_cost hp le_rfl (by unfold pt; positivity) hy)
  cases hc <;> first | omega | exact hx

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Toll
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Calc.Ray.Late
set_option maxHeartbeats 15000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {p : Parameters} {s i j k l u h B z t d g : ℕ}
variable {m L β ξ c y w : ℝ} {next : Bool}

theorem exclude_adjacent_early (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (ht : Early s j) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (he : Enough 7100 z B l u h d g) (hn : Necessary p next s i j k m L β ξ c y w) :
    False := by
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  let v := 0.04*(Calc.pt 7100)^2
  have hy := hn.cone
  rw [←cone_cost_mean hp] at hy
  rcases le_total v (minPrice i j k) with hv|hv
  · have hd := (near_early_upper hp hs hc ht hv).trans_le hy
    linarith only [hd,hn.trial,hn.nonneg]
  have hB : 0 < B := he.1
  have hd := (hn.pressure _ (B:ℝ) _ hm (Sharp.trialM_pos hz) (start_point hl hi hw)
    (by positivity)).2
  have ha := allowance hl hi hu hj hw hz he hn
  have hx := Fee.cone_growth hp (centerLo s+node j) (minPrice_nn i j k) hv
  have hf := near_early_upper hp hs hc ht (le_refl v)
  change v + _ ≤ _ at ha
  linarith only [hf,hx,ha,hn.trial,hy,hd]

theorem exclude_adjacent (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (ht : Check s t j) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (he : Enough t z B l u h d g) (hn : Necessary p next s i j k m L β ξ c y w) :
    False := by
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  let v := 0.04*(Calc.pt t)^2
  have hy := hn.cone
  rw [←cone_cost_mean hp] at hy
  rcases le_total v (minPrice i j k) with hv|hv
  · have hd := (near_bill hp hs hc ht hv).trans_le hy
    linarith only [hd,hn.trial,hn.nonneg]
  have hB : 0 < B := he.1
  have hd := (hn.pressure _ (B:ℝ) _ hm (Sharp.trialM_pos hz) (start_point hl hi hw)
    (by positivity)).2
  have ha := allowance hl hi hu hj hw hz he hn
  have hx := Fee.cone_growth hp (centerLo s+node j) (minPrice_nn i j k) hv
  have hf := near_bill hp hs hc ht (le_refl v)
  change v + _ ≤ _ at ha
  linarith only [hf,hx,ha,hn.trial,hy,hd]

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Toll
open Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- V14NewRapidHighNextStart -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

def Start (s : Nat) := Range (Early s) 101 123

private theorem p94_627_line87_101 : Range (Early 87) 101 107 := fromFin (by decide +kernel)
private theorem p94_627_line87_107 : Range (Early 87) 107 113 := fromFin (by decide +kernel)
private theorem p94_627_line87_113 : Range (Early 87) 113 119 := fromFin (by decide +kernel)
private theorem p94_627_line87_119 : Range (Early 87) 119 123 := fromFin (by decide +kernel)
private theorem p94_627_pass87 : Start 87 := (appendRange (appendRange p94_627_line87_101 p94_627_line87_107) (appendRange p94_627_line87_113 p94_627_line87_119))

private theorem p94_627_line88_101 : Range (Early 88) 101 107 := fromFin (by decide +kernel)
private theorem p94_627_line88_107 : Range (Early 88) 107 113 := fromFin (by decide +kernel)
private theorem p94_627_line88_113 : Range (Early 88) 113 119 := fromFin (by decide +kernel)
private theorem p94_627_line88_119 : Range (Early 88) 119 123 := fromFin (by decide +kernel)
private theorem p94_627_pass88 : Start 88 := (appendRange (appendRange p94_627_line88_101 p94_627_line88_107) (appendRange p94_627_line88_113 p94_627_line88_119))

private theorem p94_627_line89_101 : Range (Early 89) 101 107 := fromFin (by decide +kernel)
private theorem p94_627_line89_107 : Range (Early 89) 107 113 := fromFin (by decide +kernel)
private theorem p94_627_line89_113 : Range (Early 89) 113 119 := fromFin (by decide +kernel)
private theorem p94_627_line89_119 : Range (Early 89) 119 123 := fromFin (by decide +kernel)
private theorem p94_627_pass89 : Start 89 := (appendRange (appendRange p94_627_line89_101 p94_627_line89_107) (appendRange p94_627_line89_113 p94_627_line89_119))

private theorem p94_627_line90_101 : Range (Early 90) 101 107 := fromFin (by decide +kernel)
private theorem p94_627_line90_107 : Range (Early 90) 107 113 := fromFin (by decide +kernel)
private theorem p94_627_line90_113 : Range (Early 90) 113 119 := fromFin (by decide +kernel)
private theorem p94_627_line90_119 : Range (Early 90) 119 123 := fromFin (by decide +kernel)
private theorem p94_627_pass90 : Start 90 := (appendRange (appendRange p94_627_line90_101 p94_627_line90_107) (appendRange p94_627_line90_113 p94_627_line90_119))

private theorem p94_627_line91_101 : Range (Early 91) 101 107 := fromFin (by decide +kernel)
private theorem p94_627_line91_107 : Range (Early 91) 107 113 := fromFin (by decide +kernel)
private theorem p94_627_line91_113 : Range (Early 91) 113 119 := fromFin (by decide +kernel)
private theorem p94_627_line91_119 : Range (Early 91) 119 123 := fromFin (by decide +kernel)
private theorem p94_627_pass91 : Start 91 := (appendRange (appendRange p94_627_line91_101 p94_627_line91_107) (appendRange p94_627_line91_113 p94_627_line91_119))

private theorem p94_627_line92_101 : Range (Early 92) 101 107 := fromFin (by decide +kernel)
private theorem p94_627_line92_107 : Range (Early 92) 107 113 := fromFin (by decide +kernel)
private theorem p94_627_line92_113 : Range (Early 92) 113 119 := fromFin (by decide +kernel)
private theorem p94_627_line92_119 : Range (Early 92) 119 123 := fromFin (by decide +kernel)
private theorem p94_627_pass92 : Start 92 := (appendRange (appendRange p94_627_line92_101 p94_627_line92_107) (appendRange p94_627_line92_113 p94_627_line92_119))

theorem nearStart : Range Start 87 93 := by
  intro s hs hu
  by_cases h87 : s=87
  · subst s; exact p94_627_pass87
  by_cases h88 : s=88
  · subst s; exact p94_627_pass88
  by_cases h89 : s=89
  · subst s; exact p94_627_pass89
  by_cases h90 : s=90
  · subst s; exact p94_627_pass90
  by_cases h91 : s=91
  · subst s; exact p94_627_pass91
  have h : s=92 := by omega
  subst s; exact p94_627_pass92

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighNextCentral -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

def Central (s : Nat) := Range (Check s 7000) 123 169

private theorem p94_628_line87_123 : Range (Check 87 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_628_line87_129 : Range (Check 87 7000) 129 135 := fromFin (by decide +kernel)
private theorem p94_628_line87_135 : Range (Check 87 7000) 135 141 := fromFin (by decide +kernel)
private theorem p94_628_line87_141 : Range (Check 87 7000) 141 147 := fromFin (by decide +kernel)
private theorem p94_628_line87_147 : Range (Check 87 7000) 147 153 := fromFin (by decide +kernel)
private theorem p94_628_line87_153 : Range (Check 87 7000) 153 159 := fromFin (by decide +kernel)
private theorem p94_628_line87_159 : Range (Check 87 7000) 159 165 := fromFin (by decide +kernel)
private theorem p94_628_line87_165 : Range (Check 87 7000) 165 169 := fromFin (by decide +kernel)
private theorem p94_628_pass87 : Central 87 := (appendRange (appendRange (appendRange p94_628_line87_123 p94_628_line87_129) (appendRange p94_628_line87_135 p94_628_line87_141)) (appendRange (appendRange p94_628_line87_147 p94_628_line87_153) (appendRange p94_628_line87_159 p94_628_line87_165)))

private theorem p94_628_line88_123 : Range (Check 88 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_628_line88_129 : Range (Check 88 7000) 129 135 := fromFin (by decide +kernel)
private theorem p94_628_line88_135 : Range (Check 88 7000) 135 141 := fromFin (by decide +kernel)
private theorem p94_628_line88_141 : Range (Check 88 7000) 141 147 := fromFin (by decide +kernel)
private theorem p94_628_line88_147 : Range (Check 88 7000) 147 153 := fromFin (by decide +kernel)
private theorem p94_628_line88_153 : Range (Check 88 7000) 153 159 := fromFin (by decide +kernel)
private theorem p94_628_line88_159 : Range (Check 88 7000) 159 165 := fromFin (by decide +kernel)
private theorem p94_628_line88_165 : Range (Check 88 7000) 165 169 := fromFin (by decide +kernel)
private theorem p94_628_pass88 : Central 88 := (appendRange (appendRange (appendRange p94_628_line88_123 p94_628_line88_129) (appendRange p94_628_line88_135 p94_628_line88_141)) (appendRange (appendRange p94_628_line88_147 p94_628_line88_153) (appendRange p94_628_line88_159 p94_628_line88_165)))

private theorem p94_628_line89_123 : Range (Check 89 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_628_line89_129 : Range (Check 89 7000) 129 135 := fromFin (by decide +kernel)
private theorem p94_628_line89_135 : Range (Check 89 7000) 135 141 := fromFin (by decide +kernel)
private theorem p94_628_line89_141 : Range (Check 89 7000) 141 147 := fromFin (by decide +kernel)
private theorem p94_628_line89_147 : Range (Check 89 7000) 147 153 := fromFin (by decide +kernel)
private theorem p94_628_line89_153 : Range (Check 89 7000) 153 159 := fromFin (by decide +kernel)
private theorem p94_628_line89_159 : Range (Check 89 7000) 159 165 := fromFin (by decide +kernel)
private theorem p94_628_line89_165 : Range (Check 89 7000) 165 169 := fromFin (by decide +kernel)
private theorem p94_628_pass89 : Central 89 := (appendRange (appendRange (appendRange p94_628_line89_123 p94_628_line89_129) (appendRange p94_628_line89_135 p94_628_line89_141)) (appendRange (appendRange p94_628_line89_147 p94_628_line89_153) (appendRange p94_628_line89_159 p94_628_line89_165)))

private theorem p94_628_line90_123 : Range (Check 90 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_628_line90_129 : Range (Check 90 7000) 129 135 := fromFin (by decide +kernel)
private theorem p94_628_line90_135 : Range (Check 90 7000) 135 141 := fromFin (by decide +kernel)
private theorem p94_628_line90_141 : Range (Check 90 7000) 141 147 := fromFin (by decide +kernel)
private theorem p94_628_line90_147 : Range (Check 90 7000) 147 153 := fromFin (by decide +kernel)
private theorem p94_628_line90_153 : Range (Check 90 7000) 153 159 := fromFin (by decide +kernel)
private theorem p94_628_line90_159 : Range (Check 90 7000) 159 165 := fromFin (by decide +kernel)
private theorem p94_628_line90_165 : Range (Check 90 7000) 165 169 := fromFin (by decide +kernel)
private theorem p94_628_pass90 : Central 90 := (appendRange (appendRange (appendRange p94_628_line90_123 p94_628_line90_129) (appendRange p94_628_line90_135 p94_628_line90_141)) (appendRange (appendRange p94_628_line90_147 p94_628_line90_153) (appendRange p94_628_line90_159 p94_628_line90_165)))

private theorem p94_628_line91_123 : Range (Check 91 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_628_line91_129 : Range (Check 91 7000) 129 135 := fromFin (by decide +kernel)
private theorem p94_628_line91_135 : Range (Check 91 7000) 135 141 := fromFin (by decide +kernel)
private theorem p94_628_line91_141 : Range (Check 91 7000) 141 147 := fromFin (by decide +kernel)
private theorem p94_628_line91_147 : Range (Check 91 7000) 147 153 := fromFin (by decide +kernel)
private theorem p94_628_line91_153 : Range (Check 91 7000) 153 159 := fromFin (by decide +kernel)
private theorem p94_628_line91_159 : Range (Check 91 7000) 159 165 := fromFin (by decide +kernel)
private theorem p94_628_line91_165 : Range (Check 91 7000) 165 169 := fromFin (by decide +kernel)
private theorem p94_628_pass91 : Central 91 := (appendRange (appendRange (appendRange p94_628_line91_123 p94_628_line91_129) (appendRange p94_628_line91_135 p94_628_line91_141)) (appendRange (appendRange p94_628_line91_147 p94_628_line91_153) (appendRange p94_628_line91_159 p94_628_line91_165)))

private theorem p94_628_line92_123 : Range (Check 92 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_628_line92_129 : Range (Check 92 7000) 129 135 := fromFin (by decide +kernel)
private theorem p94_628_line92_135 : Range (Check 92 7000) 135 141 := fromFin (by decide +kernel)
private theorem p94_628_line92_141 : Range (Check 92 7000) 141 147 := fromFin (by decide +kernel)
private theorem p94_628_line92_147 : Range (Check 92 7000) 147 153 := fromFin (by decide +kernel)
private theorem p94_628_line92_153 : Range (Check 92 7000) 153 159 := fromFin (by decide +kernel)
private theorem p94_628_line92_159 : Range (Check 92 7000) 159 165 := fromFin (by decide +kernel)
private theorem p94_628_line92_165 : Range (Check 92 7000) 165 169 := fromFin (by decide +kernel)
private theorem p94_628_pass92 : Central 92 := (appendRange (appendRange (appendRange p94_628_line92_123 p94_628_line92_129) (appendRange p94_628_line92_135 p94_628_line92_141)) (appendRange (appendRange p94_628_line92_147 p94_628_line92_153) (appendRange p94_628_line92_159 p94_628_line92_165)))

theorem nearCentral : Range Central 87 93 := by
  intro s hs hu
  by_cases h87 : s=87
  · subst s; exact p94_628_pass87
  by_cases h88 : s=88
  · subst s; exact p94_628_pass88
  by_cases h89 : s=89
  · subst s; exact p94_628_pass89
  by_cases h90 : s=90
  · subst s; exact p94_628_pass90
  by_cases h91 : s=91
  · subst s; exact p94_628_pass91
  have h : s=92 := by omega
  subst s; exact p94_628_pass92

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighNextOuter -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

def Outer (s : Nat) := Range (Check s 5450) 169 194

private theorem p94_629_line87_169 : Range (Check 87 5450) 169 175 := fromFin (by decide +kernel)
private theorem p94_629_line87_175 : Range (Check 87 5450) 175 181 := fromFin (by decide +kernel)
private theorem p94_629_line87_181 : Range (Check 87 5450) 181 187 := fromFin (by decide +kernel)
private theorem p94_629_line87_187 : Range (Check 87 5450) 187 193 := fromFin (by decide +kernel)
private theorem p94_629_line87_193 : Range (Check 87 5450) 193 194 := fromFin (by decide +kernel)
private theorem p94_629_pass87 : Outer 87 := (appendRange (appendRange p94_629_line87_169 p94_629_line87_175) (appendRange p94_629_line87_181 (appendRange p94_629_line87_187 p94_629_line87_193)))

private theorem p94_629_line88_169 : Range (Check 88 5450) 169 175 := fromFin (by decide +kernel)
private theorem p94_629_line88_175 : Range (Check 88 5450) 175 181 := fromFin (by decide +kernel)
private theorem p94_629_line88_181 : Range (Check 88 5450) 181 187 := fromFin (by decide +kernel)
private theorem p94_629_line88_187 : Range (Check 88 5450) 187 193 := fromFin (by decide +kernel)
private theorem p94_629_line88_193 : Range (Check 88 5450) 193 194 := fromFin (by decide +kernel)
private theorem p94_629_pass88 : Outer 88 := (appendRange (appendRange p94_629_line88_169 p94_629_line88_175) (appendRange p94_629_line88_181 (appendRange p94_629_line88_187 p94_629_line88_193)))

private theorem p94_629_line89_169 : Range (Check 89 5450) 169 175 := fromFin (by decide +kernel)
private theorem p94_629_line89_175 : Range (Check 89 5450) 175 181 := fromFin (by decide +kernel)
private theorem p94_629_line89_181 : Range (Check 89 5450) 181 187 := fromFin (by decide +kernel)
private theorem p94_629_line89_187 : Range (Check 89 5450) 187 193 := fromFin (by decide +kernel)
private theorem p94_629_line89_193 : Range (Check 89 5450) 193 194 := fromFin (by decide +kernel)
private theorem p94_629_pass89 : Outer 89 := (appendRange (appendRange p94_629_line89_169 p94_629_line89_175) (appendRange p94_629_line89_181 (appendRange p94_629_line89_187 p94_629_line89_193)))

private theorem p94_629_line90_169 : Range (Check 90 5450) 169 175 := fromFin (by decide +kernel)
private theorem p94_629_line90_175 : Range (Check 90 5450) 175 181 := fromFin (by decide +kernel)
private theorem p94_629_line90_181 : Range (Check 90 5450) 181 187 := fromFin (by decide +kernel)
private theorem p94_629_line90_187 : Range (Check 90 5450) 187 193 := fromFin (by decide +kernel)
private theorem p94_629_line90_193 : Range (Check 90 5450) 193 194 := fromFin (by decide +kernel)
private theorem p94_629_pass90 : Outer 90 := (appendRange (appendRange p94_629_line90_169 p94_629_line90_175) (appendRange p94_629_line90_181 (appendRange p94_629_line90_187 p94_629_line90_193)))

private theorem p94_629_line91_169 : Range (Check 91 5450) 169 175 := fromFin (by decide +kernel)
private theorem p94_629_line91_175 : Range (Check 91 5450) 175 181 := fromFin (by decide +kernel)
private theorem p94_629_line91_181 : Range (Check 91 5450) 181 187 := fromFin (by decide +kernel)
private theorem p94_629_line91_187 : Range (Check 91 5450) 187 193 := fromFin (by decide +kernel)
private theorem p94_629_line91_193 : Range (Check 91 5450) 193 194 := fromFin (by decide +kernel)
private theorem p94_629_pass91 : Outer 91 := (appendRange (appendRange p94_629_line91_169 p94_629_line91_175) (appendRange p94_629_line91_181 (appendRange p94_629_line91_187 p94_629_line91_193)))

private theorem p94_629_line92_169 : Range (Check 92 5450) 169 175 := fromFin (by decide +kernel)
private theorem p94_629_line92_175 : Range (Check 92 5450) 175 181 := fromFin (by decide +kernel)
private theorem p94_629_line92_181 : Range (Check 92 5450) 181 187 := fromFin (by decide +kernel)
private theorem p94_629_line92_187 : Range (Check 92 5450) 187 193 := fromFin (by decide +kernel)
private theorem p94_629_line92_193 : Range (Check 92 5450) 193 194 := fromFin (by decide +kernel)
private theorem p94_629_pass92 : Outer 92 := (appendRange (appendRange p94_629_line92_169 p94_629_line92_175) (appendRange p94_629_line92_181 (appendRange p94_629_line92_187 p94_629_line92_193)))

theorem nearOuter : Range Outer 87 93 := by
  intro s hs hu
  by_cases h87 : s=87
  · subst s; exact p94_629_pass87
  by_cases h88 : s=88
  · subst s; exact p94_629_pass88
  by_cases h89 : s=89
  · subst s; exact p94_629_pass89
  by_cases h90 : s=90
  · subst s; exact p94_629_pass90
  by_cases h91 : s=91
  · subst s; exact p94_629_pass91
  have h : s=92 := by omega
  subst s; exact p94_629_pass92

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighNextCharge -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem p94_630_charge101 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 87 ≤ s) (hu : s < 93) (hj : 101 ≤ j) (hh : j ≤ 122)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+5 ≤ i := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=63) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  have hb := nearStart s hs hu j hj (by omega)
  exact Toll.exclude_adjacent_early (z:=65) (l:=101) (u:=126) (B:=4) (d:=20) (g:=382)
    hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn

theorem fee_start (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 87 ≤ s) (hu : s < 93) (hj : 101 ≤ j) (hh : j ≤ 122)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+5 ≤ i := by
  exact p94_630_charge101 hp hc hs hu (by omega) hh hn

private theorem p94_630_charge123 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 87 ≤ s) (hu : s < 93) (hj : 123 ≤ j) (hh : j ≤ 168)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+10 ≤ i := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=71) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  have hb := nearCentral s hs hu j hj (by omega)
  by_cases h119 : i ≤ 119
  · exact Toll.exclude_adjacent (z:=72) (l:=101) (u:=119) (B:=8) (d:=66) (g:=336)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h153 : i ≤ 153
  · exact Toll.exclude_adjacent (z:=72) (l:=120) (u:=153) (B:=4) (d:=47) (g:=431)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  exact Toll.exclude_adjacent (z:=72) (l:=154) (u:=177) (B:=1) (d:=13) (g:=601)
    hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn

theorem fee_central (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 87 ≤ s) (hu : s < 93) (hj : 123 ≤ j) (hh : j ≤ 168)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+10 ≤ i := by
  exact p94_630_charge123 hp hc hs hu (by omega) hh hn

private theorem p94_630_charge169 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 87 ≤ s) (hu : s < 93) (hj : 169 ≤ j) (hh : j ≤ 194)
    (hn : Necessary p false s i j k m L β ξ c y w) : 1000 ≤ spanGap i j := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=87) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  unfold spanGap at hx
  have hb : Check s 5450 j := by
    rcases le_or_gt 194 j with h|h
    · exact adjacent s hs hu j h (Calc.Ray.restrict hp hc hn)
    exact nearOuter s hs hu j hj h
  by_cases h139 : i ≤ 139
  · exact Toll.exclude_adjacent (z:=89) (l:=101) (u:=139) (B:=1) (d:=92) (g:=310)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h200 : i ≤ 200
  · exact Toll.exclude_adjacent (z:=89) (l:=140) (u:=200) (B:=1) (d:=53) (g:=505)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h228 : i ≤ 228
  · exact Toll.exclude_adjacent (z:=89) (l:=201) (u:=228) (B:=1) (d:=0) (g:=802)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h236 : i ≤ 236
  · exact Toll.exclude_adjacent (z:=89) (l:=229) (u:=236) (B:=1) (d:=0) (g:=914)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  exact Toll.exclude_adjacent (z:=89) (l:=237) (u:=238) (B:=1) (d:=0) (g:=946)
    hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn

private theorem p94_630_charge195 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 87 ≤ s) (hu : s < 93) (hj : 195 ≤ j) (hh : j ≤ 205)
    (hn : Necessary p false s i j k m L β ξ c y w) : 1000 ≤ spanGap i j := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=97) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  unfold spanGap at hx
  have hb : Check s 5450 j := by
    rcases le_or_gt 194 j with h|h
    · exact adjacent s hs hu j h (Calc.Ray.restrict hp hc hn)
    omega
  by_cases h143 : i ≤ 143
  · exact Toll.exclude_adjacent (z:=99) (l:=101) (u:=143) (B:=1) (d:=103) (g:=299)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h211 : i ≤ 211
  · exact Toll.exclude_adjacent (z:=99) (l:=144) (u:=211) (B:=1) (d:=60) (g:=514)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h240 : i ≤ 240
  · exact Toll.exclude_adjacent (z:=99) (l:=212) (u:=240) (B:=1) (d:=0) (g:=846)
      hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  exact Toll.exclude_adjacent (z:=99) (l:=241) (u:=241) (B:=1) (d:=0) (g:=962)
    hp hc hs hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn

theorem fee_outer (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 87 ≤ s) (hu : s < 93) (hj : 169 ≤ j) (hh : j ≤ 205)
    (hn : Necessary p false s i j k m L β ξ c y w) : 1000 ≤ spanGap i j := by
  by_cases h194 : j ≤ 194
  · exact p94_630_charge169 hp hc hs hu (by omega) h194 hn
  exact p94_630_charge195 hp hc hs hu (by omega) hh hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextFinish -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

theorem wide_stride (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+76 ≤ i := by
  rcases le_or_gt 93 s with hu|hu
  · exact first_stride hp hc hu hn
  by_contra! hd
  have hd' : i-j < 76 := by omega
  have he : ∀ t : Fin 93, Calc.Ray.stop t ≤ 206 := by decide +kernel
  have hb : Calc.Ray.stop s ≤ 206 := he ⟨s,hu⟩
  have hj' := (Calc.Ray.restrict hp hc hn).trans_le hb
  have hj := Tight.Offset.above100 hp hc hs hn
  have hg : 1000 ≤ spanGap i j := by
    by_cases h : j ≤ 122
    · exact (Tight.Offset.bottom hp hc hs hj h (fee_start hp hc hs hu hj h hn) hd' hn).elim
    by_cases hh : j ≤ 168
    · exact Tight.Offset.central hp hc hs (by omega) hh
        (fee_central hp hc hs hu (by omega) hh hn) hd' hn
    exact fee_outer hp hc hs hu (by omega) (by omega) hn
  have ht : 157 ≤ j := by unfold spanGap at hg; omega
  have hd₀ : j+37 ≤ i := by unfold spanGap at hg; omega
  have hk := small_risk hp hc hs hu ht hd₀ hd' hg hn
  have hh := small_price hn.gate (by omega) hd hk
  exact Tight.Offset.final49 hp hc hs ht hh hd₀ hd' hg hk hn

theorem wide_risk (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 27 := by
  rcases le_or_gt 93 s with hu|hu
  · exact tier_risk hp hc hu hn
  have hd := wide_stride hp hc hs hn
  exact near_risk hp hc hs hu (by omega) hn

theorem wide_first (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : TestOne i j k := by
  have hj := Tight.Offset.above100 hp hc hs hn
  have hk := wide_risk hp hc hs hn
  exact (first_exact i j k).mp (Tight.first hp hc (Or.inl (by omega)) (by omega) hk hn)

def Before87 (p : Parameters) : Prop :=
  ∀ s < 87, ∀ i j k : ℕ, (j,i,k) ∈ cells s true →
    ¬ firstOK i j k → ∀ (m L β ξ c : ℝ), RowCode s m L β ξ c →
    ∀ y w, ¬ Necessary p false s i j k m L β ξ c y w

theorem remaining_iff_before87 (hp : p.σ=5) : Remaining p false ↔ Before87 p := by
  constructor
  · intro h s hs i j k hm hg
    exact h s (by omega) i j k hm hg
  intro h s _ i j k hm hg m L β ξ c hc y w hn
  rcases le_or_gt 87 s with hs|hs
  · exact (show ¬ firstOK i j k from hg) ((first_exact i j k).mpr (wide_first hp hc hs hn))
  exact h s hs i j k hm hg m L β ξ c hc y w hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewAtlasFare -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Fare
open Parameters Local Local.Low TableBound Trace Packet Central Saving
open Saving.Hard.Price.Acc
set_option maxHeartbeats 12000000
set_option maxRecDepth 36000
set_option Elab.async false
variable {d k j : ℕ} {next : Bool}

structure Plan where
  L : ℕ
  K : ℕ

variable {b : Plan}

def near (b : Plan) (j : ℕ) :=
  (10*(35-b.K)*cosLo j+2*b.L*sinLo j+4000000000000*j*j)/10^9

def beyond (b : Plan) (j : ℕ) :=
  4000*j*(5*b.L+j)+Quarter.saved j-(10000000*b.K+1)

def bill (b : Plan) (j : ℕ) : ℕ :=
  if j < 194 then near b j else beyond b j

def ledger (b : Plan) (j : ℕ) : ℤ := bill b j

theorem front (hd : b.L ≤ d) (hk : k < b.K) (hK : b.K ≤ 27) (hj : j < 194) :
    (ledger b j:ℝ)/10^9 ≤ firstGrid (((k:ℝ)+1)/100) ((d:ℝ)/40) (step j) (step (j+1)) := by
  unfold ledger bill
  rw [if_pos hj,Int.cast_natCast]
  apply angle_grid hj (true_angles ⟨j,hj⟩) (by omega)
  apply (Nat.div_mul_le_self _ _).trans
  have hz : 35-b.K ≤ 34-k := by omega
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hz))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd))) _

theorem ready (hd : b.L ≤ d) (hk : k < b.K) (hK : b.K ≤ 27) (D : ℝ) :
    ∀ j < 800, ∃ t > 0, (ledger b j:ℝ)/10^9 ≤
      entryFloor next (((k:ℝ)+1)/100) ((d:ℝ)/40) D t j := by
  intro j hu
  have sub (t : ℝ) : savedLower (((k:ℝ)+1)/100) ((d:ℝ)/40) t j ≤
      entryFloor next (((k:ℝ)+1)/100) ((d:ℝ)/40) D t j := by
    unfold entryFloor
    split
    · exact le_max_left _ _
    exact le_rfl
  by_cases h : j < 194
  · refine ⟨1,one_pos,le_trans ?_ (sub _)⟩
    apply le_max_of_le_right
    rw [if_pos h]
    exact le_max_of_le_right (front hd hk hK h)
  obtain ⟨t,ht,he⟩ := Second.Risk27.obtain_credit (Nat.le_of_not_lt h) hu
  refine ⟨t,ht,le_trans ?_ (sub _)⟩
  rw [savedLower,if_neg h,ledger,bill,if_neg h,Int.cast_natCast]
  by_cases hz : beyond b j = 0
  · rw [hz,Nat.cast_zero,zero_div]
    exact le_max_right _ _
  apply le_max_of_le_left
  have hv : ((k:ℝ)+1)/100 ≤ 0.27 := by
    have hh : (k:ℝ) ≤ 26 := by exact_mod_cast (show k ≤ 26 by omega)
    linarith only [hh]
  have hf := div_le_div_of_nonneg_right
    (sub_le_sub_left hv ((step j)^2*shortSum (step (j+1)) t)) ht.le
  have hx : beyond b j + (10000000*(k+1)+1) ≤ 4000*j*(5*d+j)+Quarter.saved j := by
    unfold beyond at hz ⊢
    have hu' := Nat.mul_le_mul_left (4000*j) (Nat.add_le_add_left (Nat.mul_le_mul_left 5 hd) j)
    have hn := Nat.mul_le_mul_left (4000*j) (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hd) j)
    omega
  have hx' := Nat.cast_le (α:=ℝ) |>.mpr hx
  push_cast at hx'
  rw [harmonicCell]
  unfold Second.Risk27.receipt27 at he
  unfold step at he hf ⊢
  linarith only [he,hf,hx']

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Fare
end
end

/- V14NewAtlasWing -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Fare
open Parameters Local Local.Low TableBound Trace Packet Central Saving
set_option maxHeartbeats 32000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {d a j i k n c : ℕ} {x V : ℝ} {next : Bool} {b : Plan}

abbrev Strip := List (ℕ × ℕ)
variable {xs : Strip}

def wing : Strip → ℝ → ℝ
  | [], _ => 0
  | (t,w)::ys, x => (w:ℝ)*max (20*x-t) 0 + wing ys x

def value : Strip → ℕ → ℕ
  | [], _ => 0
  | (t,w)::ys, i => w*(i-t)+value ys i

def pay : Strip → ℕ → ℕ → Bool
  | [], n, _ => n == 0
  | (t,w)::ys, n, c =>
    let q := min n w
    decide (q*t ≤ c) && pay ys (n-q) (c-q*t)

theorem pay_sound (h : pay xs n c = true) (x : ℝ) :
    (n:ℝ)*(20*x) - c ≤ wing xs x := by
  induction xs generalizing n c with
  | nil =>
    simp [pay] at h
    simp [wing,h]
  | cons e ys ih =>
    obtain ⟨t,w⟩ := e
    simp only [pay,Bool.and_eq_true,decide_eq_true_eq] at h
    have hi := ih h.2
    rw [Nat.cast_sub (min_le_left _ _),Nat.cast_sub h.1,Nat.cast_mul] at hi
    have me := (mul_le_mul_of_nonneg_left (le_max_left (20*x-(t:ℝ)) 0)
      (Nat.cast_nonneg (α:=ℝ) (min n w))).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (min_le_right n w))
        (le_max_right _ _))
    rw [wing]
    linarith only [hi,me]

theorem wing_nonneg (xs : Strip) (x : ℝ) : 0 ≤ wing xs x := by
  induction xs with
  | nil => exact le_rfl
  | cons e ys ih =>
    obtain ⟨t,w⟩ := e
    rw [wing]
    exact add_nonneg (mul_nonneg (by positivity) (le_max_right _ _)) ih

theorem at_knot (xs : Strip) (i : ℕ) :
    wing xs (Saving.knot i) = (value xs i:ℝ) := by
  induction xs with
  | nil => simp [wing,value]
  | cons e ys ih =>
    obtain ⟨t,w⟩ := e
    rw [wing,ih,value,Nat.cast_add,Nat.cast_mul]
    have ht : 20*Saving.knot i = i := by unfold Saving.knot;ring
    rw [ht]
    rcases le_total t i with h|h
    · rw [Nat.cast_sub h,max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))]

def Tariff (b : Plan) (xs : Strip) :=
  ∀ j : Fin 800, pay xs ((j.val+1)*40000) (bill b j) = true

def Tail (b : Plan) (xs : Strip) :=
  ∀ i : Fin 321, (10000000:ℤ)*b.K+25000*((b.L:ℤ)-2*i.val)^2 ≤
    value xs i.val+25000*(↑(b.L+320-2*i.val):ℤ)^2

instance (b : Plan) (xs : Strip) : Decidable (Tariff b xs) := by unfold Tariff;infer_instance
instance (b : Plan) (xs : Strip) : Decidable (Tail b xs) := by unfold Tail;infer_instance

theorem tariff_le (h : Tariff b xs) (hj : j < 800) (i : ℕ) :
    (Saving.score (ledger b) i j:ℝ)/10^9 ≤ wing xs (Saving.knot i)/10^9 := by
  have hb := pay_sound (h ⟨j,hj⟩) (Saving.knot i)
  dsimp only [Fin.val_mk] at hb
  unfold Saving.score ledger
  push_cast at hb ⊢
  apply div_le_div_of_nonneg_right _ (by norm_num)
  unfold Saving.knot at hb ⊢
  linarith only [hb]

theorem far_order {g v y : ℝ} (hv : V ≤ v) (hd : g ≤ y) :
    Saving.far V y x ≤ Saving.far v g x := by
  unfold Saving.far
  rcases le_total 0 (g+8-x) with h|h
  · rw [max_eq_left h,max_eq_left (show 0 ≤ y+8-x by linarith only [h,hd])]
    linarith only [hv,hd]
  rw [max_eq_right h]
  rcases le_total 0 (y+8-x) with h'|h'
  · rw [max_eq_left h']
    linarith only [sq_nonneg (g+8-x),hd,hv]
  rw [max_eq_right h']
  have he := pow_le_pow_left₀ (show 0 ≤ x-y by linarith only [h'])
    (show x-y ≤ x-g by linarith only [hd]) 2
  linarith only [he,hv]

theorem tail_le (h : Tail b xs) (hi : i ≤ 320) (hv : V ≤ (b.K:ℝ)/100)
    (hd : b.L ≤ d) :
    Saving.far V ((d:ℝ)/40) (Saving.knot i) ≤ wing xs (Saving.knot i)/10^9 := by
  apply (far_order hv (div_le_div_of_nonneg_right (Nat.cast_le.mpr hd) (by norm_num : (0:ℝ) ≤ 40))).trans
  have ht := h ⟨i,by omega⟩
  dsimp only [Fin.val_mk] at ht
  have ht' := Int.cast_le (R:=ℝ) |>.mpr ht
  push_cast at ht'
  rw [at_knot,Saving.far,Saving.knot]
  have hz : (↑(b.L+320-2*i):ℝ) = 40*max ((b.L:ℝ)/40+8-i/20) 0 := by
    rcases le_total (2*i) (b.L+320) with hh|hh
    · have hv' := Nat.cast_le (α:=ℝ) |>.mpr hh
      rw [Nat.cast_sub hh]
      push_cast at hv' ⊢
      rw [max_eq_left (by linarith only [hv'] : 0 ≤ (b.L:ℝ)/40+8-i/20)]
      ring
    have hv' := Nat.cast_le (α:=ℝ) |>.mpr hh
    rw [Nat.sub_eq_zero_of_le hh,Nat.cast_zero]
    push_cast at hv'
    rw [max_eq_right (by linarith only [hv'] : (b.L:ℝ)/40+8-i/20 ≤ 0),mul_zero]
  rw [hz] at ht'
  linarith only [ht']

theorem ceiling (h : Tariff b xs) (ht : Tail b xs) (hi : i ≤ 320)
    (hv : V ≤ (b.K:ℝ)/100) (hd : b.L ≤ d) :
    savedCeil next V ((d:ℝ)/40) (ledger b) i ≤ wing xs (Saving.knot i)/10^9 := by
  have hh : (winningScore (ledger b) i:ℝ)/10^9 ≤ wing xs (Saving.knot i)/10^9 := by
    rw [winningScore,Int.cast_max,Int.cast_zero,←max_div_div_right (by positivity),zero_div]
    exact max_le (div_nonneg (wing_nonneg _ _) (by positivity))
      (tariff_le h (Nat.lt_succ_of_le (exact_integer (ledger b) hi).1.2.1) _)
  have he := max_le hh (tail_le ht hi hv hd)
  unfold savedCeil
  dsimp only
  split
  · exact (min_le_left _ _).trans he
  exact he

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Fare
end
end

/- V14NewAtlasWingIntegral -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Fare
open Parameters Local Local.Low TableBound Trace Packet Central Saving
set_option maxHeartbeats 22000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {d i : ℕ} {x V r u v : ℝ} {next : Bool} {b : Plan} {xs : Strip}

theorem segment (hl : Saving.knot i ≤ x) (hr : x ≤ Saving.knot (i+1)) (t : ℕ) :
    Saving.chord (Saving.knot i) (Saving.knot (i+1))
      (max (20*Saving.knot i-t) 0) (max (20*Saving.knot (i+1)-t) 0) x = max (20*x-t) 0 := by
  have hh := Second.rise i
  have ht := sub_pos.mpr hh
  unfold Saving.chord
  rcases le_or_gt t i with h|h
  · have h₁ : (t:ℝ) ≤ 20*Saving.knot i := by
      unfold Saving.knot
      linarith only [Nat.cast_le (α:=ℝ) |>.mpr h]
    rw [max_eq_left (by linarith only [h₁] : 0 ≤ 20*Saving.knot i-t),
        max_eq_left (by linarith only [hh,h₁] : 0 ≤ 20*Saving.knot (i+1)-t),
        max_eq_left (by linarith only [hl,h₁] : 0 ≤ 20*x-t)]
    field_simp
    ring
  have h₂ : 20*Saving.knot (i+1) ≤ t := by
    have hv := Nat.cast_le (α:=ℝ) |>.mpr (show i+1 ≤ t from h)
    unfold Saving.knot
    linarith only [hv]
  rw [max_eq_right (by linarith only [hh,h₂] : 20*Saving.knot i-t ≤ 0),
      max_eq_right (by linarith only [h₂] : 20*Saving.knot (i+1)-t ≤ 0),
      max_eq_right (by linarith only [hr,h₂] : 20*x-t ≤ 0)]
  ring

theorem chord_eq (hl : Saving.knot i ≤ x) (hr : x ≤ Saving.knot (i+1)) (xs : Strip) :
    Saving.chord (Saving.knot i) (Saving.knot (i+1))
      (wing xs (Saving.knot i)) (wing xs (Saving.knot (i+1))) x = wing xs x := by
  induction xs with
  | nil => simp [wing,Saving.chord]
  | cons e ys ih =>
    obtain ⟨t,w⟩ := e
    have ht := segment hl hr t
    rw [wing,wing,wing]
    unfold Saving.chord at ht ih ⊢
    linear_combination (w:ℝ)*ht + ih

theorem interpolate (hl : Saving.knot i ≤ x) (hr : x ≤ Saving.knot (i+1))
    (hu : u ≤ wing xs (Saving.knot i)/10^9) (hv : v ≤ wing xs (Saving.knot (i+1))/10^9) :
    Saving.chord (Saving.knot i) (Saving.knot (i+1)) u v x ≤ wing xs x/10^9 := by
  have ht := (sub_pos.mpr (Second.rise i)).le
  rw [←chord_eq hl hr xs]
  unfold Saving.chord
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left hu (div_nonneg (sub_nonneg.mpr hr) ht))
    (mul_le_mul_of_nonneg_left hv (div_nonneg (sub_nonneg.mpr hl) ht))) ?_
  exact le_of_eq (by ring)

private theorem p94_634_clip (p : Parameters) {f : ℝ → ℝ} (hf : Integrable f p.source) : Integrable (fun y => max (f y) 0) p.source := by
  apply ((hf.add hf.norm).const_mul (1/2:ℝ)).congr
  filter_upwards with y
  change 1/2*(f y+‖f y‖) = max (f y) 0
  rw [Real.norm_eq_abs]
  rcases le_total 0 (f y) with h|h
  · rw [max_eq_left h,abs_of_nonneg h]; ring
  rw [max_eq_right h,abs_of_nonpos h]; ring

theorem integrable (p : Parameters) (r : ℝ) (xs : Strip) :
    Integrable (fun x => wing xs (x-r)) p.source := by
  induction xs with
  | nil => exact integrable_const _
  | cons e ys ih =>
    obtain ⟨t,w⟩ := e
    have hu := (((Second.id_int p).sub (integrable_const r)).const_mul (20:ℝ)).sub
      (integrable_const (t:ℝ))
    exact ((p94_634_clip p hu).const_mul (w:ℝ)).add ih

def envelope (xs : Strip) (x : ℝ) := wing xs x/10^9 + 0.7*rightPiece 12 x

theorem total_int (p : Parameters) (r : ℝ) (xs : Strip) :
    Integrable (fun x => envelope xs (x-r)) p.source :=
  ((integrable p r xs).div_const _).add ((right_integrable p r 12).const_mul _)

theorem hats_le (hp : p.σ=5) (h : Tariff b xs) (ht : Tail b xs) (hd : b.L ≤ d)
    (hv : V ≤ (b.K:ℝ)/100) (r : ℝ) (hi : i ≤ 320) :
    Saving.hats p r (savedCeil next V ((d:ℝ)/40) (ledger b)) i +
      (∫ x in Ioi (r+Saving.knot i), envelope xs (x-r) ∂p.source) ≤
        ∫ x in Ioi r, envelope xs (x-r) ∂p.source := by
  induction i with
  | zero => simp [Saving.hats,Saving.knot]
  | succ i ih =>
    have hh := total_int p r xs
    have hl := Second.rise i
    have hu := ih (by omega)
    obtain ⟨hc,he⟩ := Saving.hat_integral hp r
      (savedCeil next V ((d:ℝ)/40) (ledger b) i)
      (savedCeil next V ((d:ℝ)/40) (ledger b) (i+1)) hl.le
    rw [Saving.split_tail hh (show r+Saving.knot i ≤ r+Saving.knot (i+1) by linarith only [hl])] at hu
    rw [Saving.hats,Finset.sum_range_succ,add_assoc,←he]
    refine le_trans (add_le_add le_rfl (add_le_add ?_ le_rfl)) hu
    apply setIntegral_mono_on hc.integrableOn hh.integrableOn measurableSet_Ioc
    intro x hx
    apply le_trans (interpolate (by linarith only [hx.1]) (by linarith only [hx.2])
      (ceiling h ht (by omega) hv hd) (ceiling h ht hi hv hd))
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))

theorem tail_point (xs : Strip) (hv : V ≤ 0.27) (hx : 16 ≤ x) :
    V+0.04*x^2 ≤ envelope xs x := by
  have hh := pow_le_pow_left₀ (show 0 ≤ x/4 by linarith only [hx])
    (show x/4 ≤ max (x-12) 0 from le_max_of_le_left (by linarith only [hx])) 2
  have hu := pow_le_pow_left₀ (by norm_num) hx 2
  unfold envelope rightPiece
  linarith only [hv,hh,hu,wing_nonneg xs x]

theorem average (hp : p.σ=5) (h : Tariff b xs) (ht : Tail b xs) (hd : b.L ≤ d)
    (hv : V ≤ (b.K:ℝ)/100) (hK : b.K ≤ 27) (r : ℝ) :
    Saving.Aupper p r V (savedCeil next V ((d:ℝ)/40) (ledger b)) ≤
      (∫ x in Ioi r, wing xs (x-r) ∂p.source)/tail p r/10^9+0.7*rightEffort p r 12 := by
  have hh := hats_le (next:=next) hp h ht hd hv r (le_refl 320)
  rw [show Saving.knot 320 = 16 by norm_num [Saving.knot]] at hh
  obtain ⟨hi,he⟩ := after_integral hp r V
  have hz : after p r V ≤ ∫ x in Ioi (r+16), envelope xs (x-r) ∂p.source := by
    rw [←he]
    apply setIntegral_mono_on hi.integrableOn (total_int p r xs).integrableOn measurableSet_Ioi
    intro x hx
    have hk : (b.K:ℝ) ≤ 27 := by exact_mod_cast hK
    exact tail_point xs (by linarith only [hv,hk])
      (by linarith only [mem_Ioi.mp hx])
  apply (div_le_div_of_nonneg_right ((add_le_add le_rfl hz).trans hh) (tpos p r).le).trans_eq
  unfold envelope
  rw [integral_add ((integrable p r xs).div_const _).integrableOn
      ((right_integrable p r 12).const_mul _).integrableOn,
    integral_div,integral_const_mul,add_div,mul_div_assoc (0.7:ℝ),
    Second.Risk27.effort hp r (by norm_num : (0:ℝ) ≤ 12)]
  ring

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Fare
end
end

/- V14NewAtlasWingPrice -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Fare
open Parameters Local Local.Low TableBound Trace Packet Central Saving Calc
set_option maxHeartbeats 32000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {d i j k n c : ℕ} {x V r u v : ℝ}
variable {next : Bool} {b : Plan} {xs : Strip}

theorem wing_mono (xs : Strip) : Monotone (wing xs) := by
  induction xs with
  | nil => intro a b _; exact le_rfl
  | cons e ys ih =>
    obtain ⟨t,w⟩ := e
    intro a b h
    rw [wing,wing]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (max_le_max (by linarith only [h]) le_rfl) (by positivity)) (ih h)

theorem wing_order (hp : p.σ=5) (h : r ≤ u) (xs : Strip) :
    (∫ x in Ioi u, wing xs (x-u) ∂p.source)/tail p u ≤
    (∫ x in Ioi r, wing xs (x-r) ∂p.source)/tail p r := by
  have he := cond_increase hp h (wing_mono xs) (integrable p r xs) (integrable p u xs)
  rw [conditional_formula,conditional_formula] at he
  exact he

def single (p : Parameters) (r s : ℝ) :=
  (Calc.rate p s-s)*(tail p s/tail p r)

private theorem p94_635_pos_int (p : Parameters) {f : ℝ → ℝ} (hf : Integrable f p.source) : Integrable (fun y => max (f y) 0) p.source := by
  apply ((hf.add hf.norm).const_mul (1/2:ℝ)).congr
  filter_upwards with y
  change 1/2*(f y+‖f y‖) = max (f y) 0
  rw [Real.norm_eq_abs]
  rcases le_total 0 (f y) with h|h
  · rw [max_eq_left h,abs_of_nonneg h]; ring
  rw [max_eq_right h,abs_of_nonpos h]; ring

theorem one (hp : p.σ=5) (r : ℝ) (t : ℕ) :
    (∫ x in Ioi r, max (20*(x-r)-(t:ℝ)) 0 ∂p.source)/tail p r =
    20*single p r (r+(t:ℝ)/20) := by
  let s := r+(t:ℝ)/20
  have hs : r ≤ s := le_add_of_nonneg_right (by positivity)
  have hi : Integrable (fun x => max (20*(x-r)-(t:ℝ)) 0) p.source :=
    p94_635_pos_int p ((((Second.id_int p).sub (integrable_const r)).const_mul (20:ℝ)).sub
      (integrable_const (t:ℝ)))
  have hz : (∫ x in Ioc r s, max (20*(x-r)-(t:ℝ)) 0 ∂p.source) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioc
      (g:=fun _ => (0:ℝ)) (fun x hx => max_eq_right (by
        have h := hx.2;unfold s at h;linarith only [h]))]
    simp
  have he : (∫ x in Ioi s, max (20*(x-r)-(t:ℝ)) 0 ∂p.source) =
      ∫ x in Ioi s, 20*(x-s) ∂p.source := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have h := mem_Ioi.mp hx
    dsimp only [s] at h ⊢
    rw [max_eq_left (by linarith only [h] : 0 ≤ 20*(x-r)-(t:ℝ))]
    ring
  rw [Saving.split_tail hi hs,hz,zero_add,he,integral_const_mul,mul_div_assoc,
      integral_sub (Second.id_int p).integrableOn (integrable_const _),
      setIntegral_const,smul_eq_mul,revenue hp]
  change 20*((25*dens p s-tail p s*s)/tail p r) = 20*single p r s
  unfold single Calc.rate
  have hs' := tpos p s
  have hr := tpos p r
  field_simp

def price (i j : ℕ) : F :=
  (hiH j-g j)*hiM j*hiH i*fall i j*frac 1 25

theorem single_le (hp : p.σ=5) (hi : 0 < i) (hj : i ≤ j) :
    single p (pt i) (pt j) ≤ (price i j).val := by
  have hpj := hi.trans_le hj
  have hx : Calc.rate p (pt j)-pt j ≤ (hiH j-g j).val := by
    apply le_trans _ (val_minus _ _)
    rw [val_g]
    exact sub_le_sub (high_rate hp hpj) le_rfl
  have he : difference j i = -difference i j := by unfold difference;ring
  rw [single,price,val_times,val_times,val_times,val_times,val_frac _ (by decide),
    Nat.cast_one,Nat.cast_ofNat]
  apply (mul_le_mul_of_nonneg_right hx (div_nonneg (tpos p _).le (tpos p _).le)).trans
  rw [ratio_eq hp,he,←mul_assoc,←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left (high_mass hp hpj) (nonneg _))
      (high_rate hp hi) (positive_rate p _).le (mul_nonneg (nonneg _) (nonneg _)))
    (fall_upper hj) (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg (nonneg _) (nonneg _)) (nonneg _))) (by norm_num)

def cost (v : F) := (v.top*10^11)/v.bot+1

theorem rounded (v : F) : v.val ≤ (cost v:ℝ)/10^11 := by
  have h := Nat.div_add_mod (v.top*10^11) v.bot
  have he : v.top*10^11 ≤ cost v*v.bot := by
    unfold cost
    rw [Nat.add_mul,one_mul,Nat.mul_comm (_/_) v.bot]
    have hm := Nat.mod_lt (v.top*10^11) v.pos
    omega
  rw [F.val,div_le_div_iff₀ (bottom_pos v) (by positivity)]
  exact_mod_cast he

def total (i : ℕ) : Strip → ℕ
  | [] => 0
  | (t,w)::ys => w*20*cost (price i (i+50*t)) + total i ys

theorem total_le (hp : p.σ=5) (hi : 0 < i) (xs : Strip) :
    (∫ x in Ioi (pt i), wing xs (x-pt i) ∂p.source)/tail p (pt i) ≤
      (total i xs:ℝ)/10^11 := by
  induction xs with
  | nil => simp [wing,total]
  | cons e ys ih =>
    obtain ⟨t,w⟩ := e
    have ht : Integrable (fun x => max (20*(x-pt i)-(t:ℝ)) 0) p.source :=
      p94_635_pos_int p ((((Second.id_int p).sub (integrable_const (pt i))).const_mul (20:ℝ)).sub
        (integrable_const (t:ℝ)))
    have he : pt i + (t:ℝ)/20 = pt (i+50*t) := by unfold pt;push_cast;ring
    simp only [wing,total]
    rw [integral_add (ht.const_mul (w:ℝ)).integrableOn (integrable p (pt i) ys).integrableOn,
      integral_const_mul,add_div,mul_div_assoc,one hp,he,Nat.cast_add,add_div]
    refine add_le_add ?_ ih
    have h := (single_le (j:=i+50*t) hp hi (by omega)).trans (rounded _)
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
      (by norm_num : 0 ≤ (20:ℝ))) (Nat.cast_nonneg (α:=ℝ) w)).trans_eq
    push_cast
    ring

def tab (i : ℕ) (xs : Strip) :=
  total i xs + 700000000*cost (Calc.charge i (i+12000))

theorem payment (hp : p.σ=5) (h : Tariff b xs) (ht : Tail b xs) (hd : b.L ≤ d)
    (hv : V ≤ (b.K:ℝ)/100) (hK : b.K ≤ 27) (hi : 0 < i) (hr : pt i ≤ r) :
    Saving.Aupper p r V (savedCeil next V ((d:ℝ)/40) (ledger b)) ≤
      (tab i xs:ℝ)/10^20 := by
  have h₁ := (wing_order hp hr xs).trans (total_le hp hi xs)
  have he : pt i + 12 = pt (i+12000) := by unfold pt;push_cast;ring
  have h₂ := (Rapid.price_order hp hr (by norm_num : (0:ℝ) ≤ 12) le_rfl).trans
    ((Calc.charge_upper hp hi (Nat.le_add_right i 12000) he).trans (rounded _))
  apply (average hp h ht hd hv hK r).trans
  unfold tab
  push_cast
  linarith only [h₁,h₂]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Fare
end
end
