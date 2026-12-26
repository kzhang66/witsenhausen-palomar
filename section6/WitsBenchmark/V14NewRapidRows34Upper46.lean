/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows34Base
public import WitsBenchmark.V14NewRapidRows34Upper51
public import WitsBenchmark.V14NewRapidRows34Bid2_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows34
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open FineGate.Force FineGate.Force.Curved.Rows60Fine FineGate.Force.Curved.CutBills
set_option maxHeartbeats 70000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s i j k : ℕ} {m L β ξ c y w a r q u : ℝ}

private theorem cell860_101 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 101 ≤ j) (hJ : j ≤ 114) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 46 ≤ k) (hK : k < 51) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨33,1,38,2,44,2⟩ 34 101 := by decide +kernel
  have hU : i ≤ 174 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 61 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu164 : i ≤ 164
  · exact press (l:=145) (U:=164) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=165) (U:=174) (K:=49) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell860_115 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 115 ≤ j) (hJ : j ≤ 119) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 46 ≤ k) (hK : k < 51) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨36,1,41,2,47,2⟩ 34 115 := by decide +kernel
  have hU : i ≤ 188 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 70 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu168 : i ≤ 168
  · exact press (l:=145) (U:=168) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu182 : i ≤ 182
  · exact press (l:=169) (U:=182) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=183) (U:=188) (K:=48) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell860_120 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 120 ≤ j) (hJ : j ≤ 123) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 46 ≤ k) (hK : k < 51) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨37,2,42,2,48,2⟩ 34 120 := by decide +kernel
  have hU : i ≤ 196 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 74 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu171 : i ≤ 171
  · exact press (l:=145) (U:=171) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu186 : i ≤ 186
  · exact press (l:=172) (U:=186) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu192 : i ≤ 192
  · exact press (l:=187) (U:=192) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=193) (U:=196) (K:=49) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell860_124 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 124 ≤ j) (hJ : j ≤ 124) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 46 ≤ k) (hK : k < 51) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨38,1,43,2,49,2⟩ 34 124 := by decide +kernel
  have hU : i ≤ 196 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 73 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu171 : i ≤ 171
  · exact press (l:=145) (U:=171) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu186 : i ≤ 186
  · exact press (l:=172) (U:=186) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu192 : i ≤ 192
  · exact press (l:=187) (U:=192) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu195 : i ≤ 195
  · exact press (l:=193) (U:=195) (K:=50) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=196) (U:=196) (K:=49) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell860_125 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 125 ≤ j) (hJ : j ≤ 128) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 46 ≤ k) (hK : k < 51) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨38,2,43,2,49,3⟩ 34 125 := by decide +kernel
  have hU : i ≤ 197 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 70 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu172 : i ≤ 172
  · exact press (l:=145) (U:=172) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu188 : i ≤ 188
  · exact press (l:=173) (U:=188) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu194 : i ≤ 194
  · exact press (l:=189) (U:=194) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu196 : i ≤ 196
  · exact press (l:=195) (U:=196) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=197) (U:=197) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell860_129 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 129 ≤ j) (hJ : j ≤ 132) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 46 ≤ k) (hK : k < 51) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨39,2,44,2,50,3⟩ 34 129 := by decide +kernel
  have hU : i ≤ 198 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 67 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu173 : i ≤ 173
  · exact press (l:=145) (U:=173) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu189 : i ≤ 189
  · exact press (l:=174) (U:=189) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu195 : i ≤ 195
  · exact press (l:=190) (U:=195) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=196) (U:=198) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell860_133 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 133 ≤ j) (hJ : j ≤ 139) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 46 ≤ k) (hK : k < 51) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨40,2,45,2,51,2⟩ 34 133 := by decide +kernel
  have hU : i ≤ 199 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 61 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu173 : i ≤ 173
  · exact press (l:=145) (U:=173) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu190 : i ≤ 190
  · exact press (l:=174) (U:=190) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu196 : i ≤ 196
  · exact press (l:=191) (U:=196) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=197) (U:=199) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell860_140 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 140 ≤ j) (hJ : j ≤ 146) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 46 ≤ k) (hK : k < 51) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨41,2,46,3,52,3⟩ 34 140 := by decide +kernel
  have hU : i ≤ 201 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 56 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu174 : i ≤ 174
  · exact press (l:=145) (U:=174) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu191 : i ≤ 191
  · exact press (l:=175) (U:=191) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu198 : i ≤ 198
  · exact press (l:=192) (U:=198) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu200 : i ≤ 200
  · exact press (l:=199) (U:=200) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=201) (U:=201) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell860_147 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 147 ≤ j) (hJ : j ≤ 156) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 46 ≤ k) (hK : k < 51) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨43,2,48,2,54,3⟩ 34 147 := by decide +kernel
  have hU : i ≤ 203 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 48 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu180 : i ≤ 180
  · exact press (l:=151) (U:=180) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu195 : i ≤ 195
  · exact press (l:=181) (U:=195) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu201 : i ≤ 201
  · exact press (l:=196) (U:=201) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=202) (U:=203) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell860_157 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 157 ≤ j) (hJ : j ≤ 167) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 46 ≤ k) (hK : k < 51) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨45,2,50,3,56,3⟩ 34 157 := by decide +kernel
  have hU : i ≤ 205 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 39 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu187 : i ≤ 187
  · exact press (l:=161) (U:=187) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu199 : i ≤ 199
  · exact press (l:=188) (U:=199) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu204 : i ≤ 204
  · exact press (l:=200) (U:=204) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=205) (U:=205) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell860_168 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 168 ≤ j) (hJ : j ≤ 181) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 46 ≤ k) (hK : k < 51) (_hg : spanGap i j < 860)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨47,3,53,2,58,4⟩ 34 168 := by decide +kernel
  have hU : i ≤ 208 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 28 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu195 : i ≤ 195
  · exact press (l:=172) (U:=195) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu205 : i ≤ 205
  · exact press (l:=196) (U:=205) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=206) (U:=208) (K:=51) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

theorem spread860 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s) (hS : s < 40)
    (hk : 46 ≤ k) (hK : k < 51) (hn : Necessary p false s i j k m L β ξ c y w) :
    860 ≤ spanGap i j := by
  by_contra! hg
  obtain ⟨hj,hJ,hd,_,hg',_,_⟩ := early_limits hp hr hS (by omega) hn
  have h₀ : 145 ≤ i := by unfold spanGap at hg'; omega
  have hj' : 101 ≤ j := by
    exact hj
  by_cases h114 : j ≤ 114
  · exact cell860_101 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h119 : j ≤ 119
  · exact cell860_115 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h123 : j ≤ 123
  · exact cell860_120 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h124 : j ≤ 124
  · exact cell860_124 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h128 : j ≤ 128
  · exact cell860_125 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h132 : j ≤ 132
  · exact cell860_129 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h139 : j ≤ 139
  · exact cell860_133 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h146 : j ≤ 146
  · exact cell860_140 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h156 : j ≤ 156
  · exact cell860_147 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h167 : j ≤ 167
  · exact cell860_157 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  exact cell860_168 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
end Wits.Gaussian.V14.Geo.OuterTrial.Rows34
end

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows34
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open FineGate.Force FineGate.Force.Curved.Rows60Fine FineGate.Force.Curved.CutBills
set_option maxHeartbeats 70000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s i j k : ℕ} {m L β ξ c y w a r q u : ℝ}
open Gain.Rows60Rapid Gain.Rows60Pack Gain.Rows40Pack Gain.Rows34Pack
private def bid48E_lower43_53 : Gain.Quote := {lower43_53 with k := 50}
private theorem bid48E_lower43_53_ok : Gain.Good bid48E_lower43_53 :=
  limit_quote lower43_53_ok (k:=50) (by decide)
private theorem band48E_40 :
    Gain.Rows34Harm.HarmBand bid48E_lower43_53 48 21225 24275 1000 1175 2392 := by decide +kernel
private theorem band48E_48 :
    Gain.Rows34Harm.HarmBand bid48E_lower43_53 48 21300 24275 1200 1350 2239 := by decide +kernel
private theorem band48E_55 :
    Gain.Rows34Harm.HarmBand bid48E_lower43_53 48 21375 24275 1375 1525 2114 := by decide +kernel
private theorem band48E_62 :
    Gain.Rows34Harm.HarmBand bid48E_lower43_53 48 21475 24275 1550 1650 1999 := by decide +kernel
private theorem band48E_67 :
    Gain.Rows34Harm.HarmBand bid48E_lower43_53 48 21550 24275 1675 1750 1922 := by decide +kernel
private theorem band48E_71 :
    Gain.Rows34Harm.HarmBand bid48E_lower43_53 48 21600 24275 1775 1800 1863 := by decide +kernel
private theorem band48E_73 :
    Gain.Rows34Harm.HarmBand bid48E_lower43_53 48 21625 24275 1825 1850 1834 := by decide +kernel
private theorem band48E_75 :
    Gain.Rows34Harm.HarmBand bid48E_lower43_53 48 21650 24275 1875 1875 1807 := by decide +kernel
private def bid48E_lower44_50 : Gain.Quote := {lower44_50 with k := 50}
private theorem bid48E_lower44_50_ok : Gain.Good bid48E_lower44_50 :=
  limit_quote lower44_50_ok (k:=50) (by decide)
private theorem band48E_76 :
    Gain.Rows34Harm.HarmBand bid48E_lower44_50 48 21675 24275 1900 2100 1793 := by decide +kernel
private def bid48E_lower47_50 : Gain.Quote := {lower47_50 with k := 50}
private theorem bid48E_lower47_50_ok : Gain.Good bid48E_lower47_50 :=
  limit_quote lower47_50_ok (k:=50) (by decide)
private theorem band48E_85 :
    Gain.Rows34Harm.HarmBand bid48E_lower47_50 48 21800 24275 2125 2525 1676 := by decide +kernel
private def bid48E_lower50_50 : Gain.Quote := {lower50_50 with k := 50}
private theorem bid48E_lower50_50_ok : Gain.Good bid48E_lower50_50 :=
  limit_quote lower50_50_ok (k:=50) (by decide)
private theorem band48E_102 :
    Gain.Rows34Harm.HarmBand bid48E_lower50_50 48 22100 24275 2550 2900 1485 := by decide +kernel
private def bid48E_high600 : Gain.Quote := {high600 with k := 50}
private theorem bid48E_high600_ok : Gain.Good bid48E_high600 :=
  limit_quote high600_ok (k:=50) (by decide)
private theorem band48E_117 :
    Gain.Rows60Rapid.Band bid48E_high600 48 22375 24275 2925 3300 1691 := by decide +kernel
private theorem band48E_133 :
    Gain.Rows60Rapid.Band bid48E_high600 48 22675 24275 3325 3425 1555 := by decide +kernel

theorem range48E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 860 ≤ spanGap i j)
    (hk : 48 ≤ k) (hK : k ≤ 50) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 40 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=51) (J:=167) (Z:=40) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 137 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h47 : i-j ≤ 47
  · have hj' := Rows40.cornerSplitJ (d:=40) (t:=109) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid48E_lower43_53_ok band48E_40 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h54 : i-j ≤ 54
  · have hj' := Rows40.cornerSplitJ (d:=48) (t:=112) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid48E_lower43_53_ok band48E_48 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h61 : i-j ≤ 61
  · have hj' := Rows40.cornerSplitJ (d:=55) (t:=115) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid48E_lower43_53_ok band48E_55 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h66 : i-j ≤ 66
  · have hj' := Rows40.cornerSplitJ (d:=62) (t:=119) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid48E_lower43_53_ok band48E_62 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h70 : i-j ≤ 70
  · have hj' := Rows40.cornerSplitJ (d:=67) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid48E_lower43_53_ok band48E_67 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h72 : i-j ≤ 72
  · have hj' := Rows40.cornerSplitJ (d:=71) (t:=124) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid48E_lower43_53_ok band48E_71 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h74 : i-j ≤ 74
  · have hj' := Rows40.cornerSplitJ (d:=73) (t:=125) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid48E_lower43_53_ok band48E_73 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h75 : i-j ≤ 75
  · have hj' := Rows40.cornerSplitJ (d:=75) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid48E_lower43_53_ok band48E_75 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h84 : i-j ≤ 84
  · have hj' := Rows40.cornerSplitJ (d:=76) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid48E_lower44_50_ok band48E_76 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h101 : i-j ≤ 101
  · have hj' := Rows40.cornerSplitJ (d:=85) (t:=132) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid48E_lower47_50_ok band48E_85 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h116 : i-j ≤ 116
  · have hj' := Rows40.cornerSplitJ (d:=102) (t:=144) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid48E_lower50_50_ok band48E_102 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h132 : i-j ≤ 132
  · have hj' := Rows40.cornerSplitJ (d:=117) (t:=155) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid48E_high600_ok band48E_117 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := Rows40.cornerSplitJ (d:=133) (t:=167) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid48E_high600_ok band48E_133 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid46E_brief43_47_40 : Gain.Quote := {brief43_47_40 with k := 47}
private theorem bid46E_brief43_47_40_ok : Gain.Good bid46E_brief43_47_40 :=
  limit_quote brief43_47_40_ok (k:=47) (by decide)
private theorem band46E_43 :
    Gain.Rows34Harm.HarmBand bid46E_brief43_47_40 46 21175 24275 1075 1350 2206 := by decide +kernel
private theorem band46E_55 :
    Gain.Rows34Harm.HarmBand bid46E_brief43_47_40 46 21300 24275 1375 1600 1990 := by decide +kernel
private theorem band46E_65 :
    Gain.Rows34Harm.HarmBand bid46E_brief43_47_40 46 21425 24275 1625 1800 1832 := by decide +kernel
private theorem band46E_73 :
    Gain.Rows34Harm.HarmBand bid46E_brief43_47_40 46 21550 24275 1825 1925 1717 := by decide +kernel
private def bid46E_lower44_49 : Gain.Quote := {lower44_49 with k := 47}
private theorem bid46E_lower44_49_ok : Gain.Good bid46E_lower44_49 :=
  limit_quote lower44_49_ok (k:=47) (by decide)
private theorem band46E_78 :
    Gain.Rows34Harm.HarmBand bid46E_lower44_49 46 21625 24275 1950 2075 1651 := by decide +kernel
private def bid46E_lower46_49 : Gain.Quote := {lower46_49 with k := 47}
private theorem bid46E_lower46_49_ok : Gain.Good bid46E_lower46_49 :=
  limit_quote lower46_49_ok (k:=47) (by decide)
private theorem band46E_84 :
    Gain.Rows34Harm.HarmBand bid46E_lower46_49 46 21725 24275 2100 2350 1576 := by decide +kernel
private def bid46E_high982 : Gain.Quote := {high982 with k := 47}
private theorem bid46E_high982_ok : Gain.Good bid46E_high982 :=
  limit_quote high982_ok (k:=47) (by decide)
private theorem band46E_95 :
    Gain.Rows34Harm.HarmBand bid46E_high982 46 21900 24275 2375 2875 1452 := by decide +kernel
private theorem band46E_116 :
    Gain.Rows34Harm.HarmBand bid46E_high982 46 22275 24275 2900 3100 1300 := by decide +kernel
private def bid46E_high600 : Gain.Quote := {high600 with k := 47}
private theorem bid46E_high600_ok : Gain.Good bid46E_high600 :=
  limit_quote high600_ok (k:=47) (by decide)
private theorem band46E_125 :
    Gain.Rows60Rapid.Band bid46E_high600 46 22450 24275 3125 3300 1541 := by decide +kernel
private def bid46E_high640 : Gain.Quote := {high640 with k := 47}
private theorem bid46E_high640_ok : Gain.Good bid46E_high640 :=
  limit_quote high640_ok (k:=47) (by decide)
private theorem band46E_133 :
    Gain.Rows60Rapid.Band bid46E_high640 46 22625 24275 3325 3500 1477 := by decide +kernel

theorem range46E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 860 ≤ spanGap i j)
    (hk : 46 ≤ k) (hK : k ≤ 47) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 43 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=48) (J:=163) (Z:=43) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 140 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h54 : i-j ≤ 54
  · have hj' := Rows40.cornerSplitJ (d:=43) (t:=107) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid46E_brief43_47_40_ok band46E_43 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h64 : i-j ≤ 64
  · have hj' := Rows40.cornerSplitJ (d:=55) (t:=112) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid46E_brief43_47_40_ok band46E_55 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h72 : i-j ≤ 72
  · have hj' := Rows40.cornerSplitJ (d:=65) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid46E_brief43_47_40_ok band46E_65 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h77 : i-j ≤ 77
  · have hj' := Rows40.cornerSplitJ (d:=73) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid46E_brief43_47_40_ok band46E_73 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h83 : i-j ≤ 83
  · have hj' := Rows40.cornerSplitJ (d:=78) (t:=125) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid46E_lower44_49_ok band46E_78 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h94 : i-j ≤ 94
  · have hj' := Rows40.cornerSplitJ (d:=84) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid46E_lower46_49_ok band46E_84 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h115 : i-j ≤ 115
  · have hj' := Rows40.cornerSplitJ (d:=95) (t:=136) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid46E_high982_ok band46E_95 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h124 : i-j ≤ 124
  · have hj' := Rows40.cornerSplitJ (d:=116) (t:=151) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid46E_high982_ok band46E_116 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h132 : i-j ≤ 132
  · have hj' := Rows40.cornerSplitJ (d:=125) (t:=158) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid46E_high600_ok band46E_125 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := Rows40.cornerSplitJ (d:=133) (t:=165) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid46E_high640_ok band46E_133 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn

theorem below46 : Below 34 46 := by
  intro p s i j k m L β ξ c y w hp hr hs hS hn
  by_contra! hk
  have hu := below51 hp hr hs hS hn
  obtain ⟨hj,hJ,hd',_⟩ := early_limits hp hr hS (by omega) hn
  have hd : j < i := by omega
  have hc := (early_price hp hr hS hn).1
  have hg := spread860 hp hr hs hS hk hu hn
  by_cases h48 : 48 ≤ k
  · exact range48E hp hs hS hj hJ hg h48 (by omega) hd hc hn
  exact range46E hp hs hS hj hJ hg hk (by omega) hd hc hn

theorem actual46 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (18.5:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.46 := by
  have ha' : a ∈ Icc (centerLo 34) 28.75 := by
    rw [show centerLo 34 = (18.5:ℝ) by norm_num [centerLo]]
    exact ha
  have he := lift_real (by decide : 8 ≤ (34:ℕ)) (by decide : 27 ≤ (46:ℕ))
    below46 ht hp hk hi ha' ho hq hu hc
  norm_num at he ⊢
  exact he

end Wits.Gaussian.V14.Geo.OuterTrial.Rows34
