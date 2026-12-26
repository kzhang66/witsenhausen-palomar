/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows34Base
public import WitsBenchmark.V14NewRapidRows34Upper29
public import WitsBenchmark.V14NewRapidRows34Bid4_T
public import WitsBenchmark.V14NewRapidRows34Small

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

private theorem cell960_101 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 101 ≤ j) (hJ : j ≤ 107) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 27 ≤ k) (hK : k < 29) (_hg : spanGap i j < 960)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨33,1,38,2,44,2⟩ 34 101 := by decide +kernel
  have hU : i ≤ 205 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 99 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu180 : i ≤ 180
  · exact press (l:=145) (U:=180) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu200 : i ≤ 200
  · exact press (l:=181) (U:=200) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=201) (U:=205) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell960_108 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 108 ≤ j) (hJ : j ≤ 111) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 27 ≤ k) (hK : k < 29) (_hg : spanGap i j < 960)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨34,2,39,2,45,3⟩ 34 108 := by decide +kernel
  have hU : i ≤ 213 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 103 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu183 : i ≤ 183
  · exact press (l:=145) (U:=183) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu204 : i ≤ 204
  · exact press (l:=184) (U:=204) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu211 : i ≤ 211
  · exact press (l:=205) (U:=211) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=212) (U:=213) (K:=28) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell960_112 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 112 ≤ j) (hJ : j ≤ 117) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 27 ≤ k) (hK : k < 29) (_hg : spanGap i j < 960)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨35,2,40,2,46,3⟩ 34 112 := by decide +kernel
  have hU : i ≤ 215 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 99 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu184 : i ≤ 184
  · exact press (l:=145) (U:=184) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu205 : i ≤ 205
  · exact press (l:=185) (U:=205) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu212 : i ≤ 212
  · exact press (l:=206) (U:=212) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu214 : i ≤ 214
  · exact press (l:=213) (U:=214) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=215) (U:=215) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell960_118 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 118 ≤ j) (hJ : j ≤ 122) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 27 ≤ k) (hK : k < 29) (_hg : spanGap i j < 960)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨36,2,42,2,47,3⟩ 34 118 := by decide +kernel
  have hU : i ≤ 216 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 95 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu185 : i ≤ 185
  · exact press (l:=145) (U:=185) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu206 : i ≤ 206
  · exact press (l:=186) (U:=206) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu213 : i ≤ 213
  · exact press (l:=207) (U:=213) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu215 : i ≤ 215
  · exact press (l:=214) (U:=215) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=216) (U:=216) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell960_123 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 123 ≤ j) (hJ : j ≤ 127) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 27 ≤ k) (hK : k < 29) (_hg : spanGap i j < 960)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨37,2,43,2,48,3⟩ 34 123 := by decide +kernel
  have hU : i ≤ 217 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 91 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu186 : i ≤ 186
  · exact press (l:=145) (U:=186) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu208 : i ≤ 208
  · exact press (l:=187) (U:=208) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu215 : i ≤ 215
  · exact press (l:=209) (U:=215) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=216) (U:=217) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell960_128 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 128 ≤ j) (hJ : j ≤ 132) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 27 ≤ k) (hK : k < 29) (_hg : spanGap i j < 960)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨39,1,44,2,50,2⟩ 34 128 := by decide +kernel
  have hU : i ≤ 218 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 87 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu186 : i ≤ 186
  · exact press (l:=145) (U:=186) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu209 : i ≤ 209
  · exact press (l:=187) (U:=209) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu216 : i ≤ 216
  · exact press (l:=210) (U:=216) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=217) (U:=218) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell960_133 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 133 ≤ j) (hJ : j ≤ 145) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 27 ≤ k) (hK : k < 29) (_hg : spanGap i j < 960)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨40,2,45,2,51,2⟩ 34 133 := by decide +kernel
  have hU : i ≤ 221 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 77 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu188 : i ≤ 188
  · exact press (l:=145) (U:=188) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu211 : i ≤ 211
  · exact press (l:=189) (U:=211) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu218 : i ≤ 218
  · exact press (l:=212) (U:=218) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu220 : i ≤ 220
  · exact press (l:=219) (U:=220) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=221) (U:=221) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell960_146 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 146 ≤ j) (hJ : j ≤ 159) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 27 ≤ k) (hK : k < 29) (_hg : spanGap i j < 960)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨43,2,48,2,54,2⟩ 34 146 := by decide +kernel
  have hU : i ≤ 223 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 65 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu194 : i ≤ 194
  · exact press (l:=150) (U:=194) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu216 : i ≤ 216
  · exact press (l:=195) (U:=216) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu222 : i ≤ 222
  · exact press (l:=217) (U:=222) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=223) (U:=223) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell960_160 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 160 ≤ j) (hJ : j ≤ 174) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 27 ≤ k) (hK : k < 29) (_hg : spanGap i j < 960)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨46,2,51,2,57,3⟩ 34 160 := by decide +kernel
  have hU : i ≤ 226 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 53 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu205 : i ≤ 205
  · exact press (l:=164) (U:=205) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu222 : i ≤ 222
  · exact press (l:=206) (U:=222) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=223) (U:=226) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell960_175 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 175 ≤ j) (hJ : j ≤ 181) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 27 ≤ k) (hK : k < 29) (_hg : spanGap i j < 960)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨49,2,54,3,60,3⟩ 34 175 := by decide +kernel
  have hU : i ≤ 228 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 48 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu215 : i ≤ 215
  · exact press (l:=179) (U:=215) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu227 : i ≤ 227
  · exact press (l:=216) (U:=227) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=228) (U:=228) (K:=29) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

theorem spread960 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s) (hS : s < 40)
    (hk : 27 ≤ k) (hK : k < 29) (hn : Necessary p false s i j k m L β ξ c y w) :
    960 ≤ spanGap i j := by
  by_contra! hg
  obtain ⟨hj,hJ,hd,_,hg',_,_⟩ := early_limits hp hr hS (by omega) hn
  have h₀ : 145 ≤ i := by unfold spanGap at hg'; omega
  have hj' : 101 ≤ j := by
    exact hj
  by_cases h107 : j ≤ 107
  · exact cell960_101 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h111 : j ≤ 111
  · exact cell960_108 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h117 : j ≤ 117
  · exact cell960_112 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h122 : j ≤ 122
  · exact cell960_118 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h127 : j ≤ 127
  · exact cell960_123 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h132 : j ≤ 132
  · exact cell960_128 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h145 : j ≤ 145
  · exact cell960_133 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h159 : j ≤ 159
  · exact cell960_146 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h174 : j ≤ 174
  · exact cell960_160 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  exact cell960_175 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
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
private def bid28E_lower48_28 : Gain.Quote := {lower48_28 with k := 28}
private theorem bid28E_lower48_28_ok : Gain.Good bid28E_lower48_28 :=
  limit_quote lower48_28_ok (k:=28) (by decide)
private def grid28E_75 : Gain.Early.Band := ⟨75,29,5278,3032,0⟩
private theorem grid28E_75_ok : Gain.Early.Rows40Advanced.Raised grid28E_75 := by decide +kernel
private theorem band28E_75 :
    Gain.Rows60Rapid.FirstGrid.Region grid28E_75 bid28E_lower48_28 28 21025 24275 83 := by decide +kernel
private theorem band28E_84 :
    Gain.Rows34Broad.Region bid28E_lower48_28 28 21025 24275 105 := by decide +kernel
private def bid28E_lower49_30 : Gain.Quote := {lower49_30 with k := 28}
private theorem bid28E_lower49_30_ok : Gain.Good bid28E_lower49_30 :=
  limit_quote lower49_30_ok (k:=28) (by decide)
private theorem band28E_106 :
    Gain.Rows40LowCost.Region bid28E_lower49_30 28 21400 24275 106 := by decide +kernel
private def bid28E_brief50_28_28 : Gain.Quote := {brief50_28_28 with k := 28}
private theorem bid28E_brief50_28_28_ok : Gain.Good bid28E_brief50_28_28 :=
  limit_quote brief50_28_28_ok (k:=28) (by decide)
private theorem band28E_107 :
    Gain.Rows40LowCost.Region bid28E_brief50_28_28 28 21425 24275 109 := by decide +kernel
private def bid28E_lower51_29 : Gain.Quote := {lower51_29 with k := 28}
private theorem bid28E_lower51_29_ok : Gain.Good bid28E_lower51_29 :=
  limit_quote lower51_29_ok (k:=28) (by decide)
private theorem band28E_110 :
    Gain.Rows40LowCost.Region bid28E_lower51_29 28 21500 24275 115 := by decide +kernel
private def bid28E_high991 : Gain.Quote := {high991 with k := 28}
private theorem bid28E_high991_ok : Gain.Good bid28E_high991 :=
  limit_quote high991_ok (k:=28) (by decide)
private theorem band28E_116 :
    Gain.Rows40LowCost.Region bid28E_high991 28 21625 24275 120 := by decide +kernel
private def bid28E_high990 : Gain.Quote := {high990 with k := 28}
private theorem bid28E_high990_ok : Gain.Good bid28E_high990 :=
  limit_quote high990_ok (k:=28) (by decide)
private theorem band28E_121 :
    Gain.Rows40LowCost.Region bid28E_high990 28 21750 24275 127 := by decide +kernel
private def bid28E_high589 : Gain.Quote := {high589 with k := 28}
private theorem bid28E_high589_ok : Gain.Good bid28E_high589 :=
  limit_quote high589_ok (k:=28) (by decide)
private theorem band28E_128 :
    Gain.Rows40LowCost.Region bid28E_high589 28 21925 24275 136 := by decide +kernel
private def bid28E_high639 : Gain.Quote := {high639 with k := 28}
private theorem bid28E_high639_ok : Gain.Good bid28E_high639 :=
  limit_quote high639_ok (k:=28) (by decide)
private theorem band28E_137 :
    Gain.Rows40LowCost.Region bid28E_high639 28 22125 24275 146 := by decide +kernel
private def bid28E_lower65_30 : Gain.Quote := {lower65_30 with k := 28}
private theorem bid28E_lower65_30_ok : Gain.Good bid28E_lower65_30 :=
  limit_quote lower65_30_ok (k:=28) (by decide)
private theorem band28E_147 :
    Gain.Rows40LowCost.Region bid28E_lower65_30 28 22350 24275 150 := by decide +kernel
private def bid28E_brief69_28_20 : Gain.Quote := {brief69_28_20 with k := 28}
private theorem bid28E_brief69_28_20_ok : Gain.Good bid28E_brief69_28_20 :=
  limit_quote brief69_28_20_ok (k:=28) (by decide)
private theorem band28E_151 :
    Gain.Rows40LowCost.Region bid28E_brief69_28_20 28 22450 24275 153 := by decide +kernel
private def bid28E_high709 : Gain.Quote := {high709 with k := 28}
private theorem bid28E_high709_ok : Gain.Good bid28E_high709 :=
  limit_quote high709_ok (k:=28) (by decide)
private theorem band28E_154 :
    Gain.Rows40LowCost.Region bid28E_high709 28 22525 24275 163 := by decide +kernel

theorem range28E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 960 ≤ spanGap i j)
    (hk : 28 ≤ k) (hK : k ≤ 28) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 75 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=29) (J:=148) (Z:=75) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 163 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h83 : i-j ≤ 83
  · have hj' := Rows40.cornerSplitJ (d:=75) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid28E_75_ok bid28E_lower48_28_ok band28E_75 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 75 ≤ i-j; omega) (by omega)
      hk hK (by change k < 29; omega) hn
  by_cases h105 : i-j ≤ 105
  · have hj' := Rows40.cornerSplitJ (d:=84) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Broad.reject hp bid28E_lower48_28_ok band28E_84 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h106 : i-j ≤ 106
  · have hj' := Rows40.cornerSplitJ (d:=106) (t:=116) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28E_lower49_30_ok band28E_106 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h109 : i-j ≤ 109
  · have hj' := Rows40.cornerSplitJ (d:=107) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28E_brief50_28_28_ok band28E_107 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h115 : i-j ≤ 115
  · have hj' := Rows40.cornerSplitJ (d:=110) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28E_lower51_29_ok band28E_110 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h120 : i-j ≤ 120
  · have hj' := Rows40.cornerSplitJ (d:=116) (t:=125) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1060 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28E_high991_ok band28E_116 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h127 : i-j ≤ 127
  · have hj' := Rows40.cornerSplitJ (d:=121) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1080 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28E_high990_ok band28E_121 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h136 : i-j ≤ 136
  · have hj' := Rows40.cornerSplitJ (d:=128) (t:=137) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1160 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28E_high589_ok band28E_128 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h146 : i-j ≤ 146
  · have hj' := Rows40.cornerSplitJ (d:=137) (t:=145) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1260 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28E_high639_ok band28E_137 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h150 : i-j ≤ 150
  · have hj' := Rows40.cornerSplitJ (d:=147) (t:=154) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1300 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28E_lower65_30_ok band28E_147 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h153 : i-j ≤ 153
  · have hj' := Rows40.cornerSplitJ (d:=151) (t:=158) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1380 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid28E_brief69_28_20_ok band28E_151 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  have hj' := Rows40.cornerSplitJ (d:=154) (t:=161) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1400 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows40LowCost.reject hp bid28E_high709_ok band28E_154 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
private def bid27E_brief48_27_24 : Gain.Quote := {brief48_27_24 with k := 27}
private theorem bid27E_brief48_27_24_ok : Gain.Good bid27E_brief48_27_24 :=
  limit_quote brief48_27_24_ok (k:=27) (by decide)
private def grid27E_76 : Gain.Early.Band := ⟨76,28,5319,3009,0⟩
private theorem grid27E_76_ok : Gain.Early.Rows40Advanced.Raised grid27E_76 := by decide +kernel
private theorem band27E_76 :
    Gain.Rows60Rapid.FirstGrid.Region grid27E_76 bid27E_brief48_27_24 27 21025 24275 81 := by decide +kernel
private def grid27E_82 : Gain.Early.Band := ⟨82,28,5468,2927,0⟩
private theorem grid27E_82_ok : Gain.Early.Rows40Advanced.Raised grid27E_82 := by decide +kernel
private theorem band27E_82 :
    Gain.Rows60Rapid.FirstGrid.Region grid27E_82 bid27E_brief48_27_24 27 21025 24275 82 := by decide +kernel
private def grid27E_83 : Gain.Early.Band := ⟨83,28,5493,2913,0⟩
private theorem grid27E_83_ok : Gain.Early.Rows40Advanced.Raised grid27E_83 := by decide +kernel
private theorem band27E_83 :
    Gain.Rows60Rapid.FirstGrid.Region grid27E_83 bid27E_brief48_27_24 27 21025 24275 83 := by decide +kernel
private theorem band27E_84 :
    Gain.Rows34Broad.Region bid27E_brief48_27_24 27 21025 24275 101 := by decide +kernel
private def bid27E_lower48_28 : Gain.Quote := {lower48_28 with k := 27}
private theorem bid27E_lower48_28_ok : Gain.Good bid27E_lower48_28 :=
  limit_quote lower48_28_ok (k:=27) (by decide)
private theorem band27E_102 :
    Gain.Rows34Small.Region bid27E_lower48_28 27 21275 24275 106 := by decide +kernel
private def bid27E_lower49_27 : Gain.Quote := {lower49_27 with k := 27}
private theorem bid27E_lower49_27_ok : Gain.Good bid27E_lower49_27 :=
  limit_quote lower49_27_ok (k:=27) (by decide)
private theorem band27E_107 :
    Gain.Rows34Small.Region bid27E_lower49_27 27 21375 24275 111 := by decide +kernel
private def bid27E_lower51_29 : Gain.Quote := {lower51_29 with k := 27}
private theorem bid27E_lower51_29_ok : Gain.Good bid27E_lower51_29 :=
  limit_quote lower51_29_ok (k:=27) (by decide)
private theorem band27E_112 :
    Gain.Rows34Small.Region bid27E_lower51_29 27 21500 24275 114 := by decide +kernel
private def bid27E_lower52_27 : Gain.Quote := {lower52_27 with k := 27}
private theorem bid27E_lower52_27_ok : Gain.Good bid27E_lower52_27 :=
  limit_quote lower52_27_ok (k:=27) (by decide)
private theorem band27E_115 :
    Gain.Rows34Small.Region bid27E_lower52_27 27 21575 24275 122 := by decide +kernel
private def bid27E_high990 : Gain.Quote := {high990 with k := 27}
private theorem bid27E_high990_ok : Gain.Good bid27E_high990 :=
  limit_quote high990_ok (k:=27) (by decide)
private theorem band27E_123 :
    Gain.Rows34Small.Region bid27E_high990 27 21750 24275 127 := by decide +kernel
private def bid27E_high589 : Gain.Quote := {high589 with k := 27}
private theorem bid27E_high589_ok : Gain.Good bid27E_high589 :=
  limit_quote high589_ok (k:=27) (by decide)
private theorem band27E_128 :
    Gain.Rows34Small.Region bid27E_high589 27 21875 24275 137 := by decide +kernel
private def bid27E_high639 : Gain.Quote := {high639 with k := 27}
private theorem bid27E_high639_ok : Gain.Good bid27E_high639 :=
  limit_quote high639_ok (k:=27) (by decide)
private theorem band27E_138 :
    Gain.Rows34Small.Region bid27E_high639 27 22125 24275 148 := by decide +kernel
private def bid27E_high992 : Gain.Quote := {high992 with k := 27}
private theorem bid27E_high992_ok : Gain.Good bid27E_high992 :=
  limit_quote high992_ok (k:=27) (by decide)
private theorem band27E_149 :
    Gain.Rows34Small.Region bid27E_high992 27 22375 24275 165 := by decide +kernel

theorem range27E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 960 ≤ spanGap i j)
    (hk : 27 ≤ k) (hK : k ≤ 27) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 76 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=28) (J:=147) (Z:=76) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 165 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h81 : i-j ≤ 81
  · have hj' := Rows40.cornerSplitJ (d:=76) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid27E_76_ok bid27E_brief48_27_24_ok band27E_76 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 76 ≤ i-j; omega) (by omega)
      hk hK (by change k < 28; omega) hn
  by_cases h82 : i-j ≤ 82
  · have hj' := Rows40.cornerSplitJ (d:=82) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid27E_82_ok bid27E_brief48_27_24_ok band27E_82 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 82 ≤ i-j; omega) (by omega)
      hk hK (by change k < 28; omega) hn
  by_cases h83 : i-j ≤ 83
  · have hj' := Rows40.cornerSplitJ (d:=83) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid27E_83_ok bid27E_brief48_27_24_ok band27E_83 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 83 ≤ i-j; omega) (by omega)
      hk hK (by change k < 28; omega) hn
  by_cases h101 : i-j ≤ 101
  · have hj' := Rows40.cornerSplitJ (d:=84) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Broad.reject hp bid27E_brief48_27_24_ok band27E_84 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h106 : i-j ≤ 106
  · have hj' := Rows40.cornerSplitJ (d:=102) (t:=111) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Small.reject hp bid27E_lower48_28_ok band27E_102 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h111 : i-j ≤ 111
  · have hj' := Rows40.cornerSplitJ (d:=107) (t:=115) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Small.reject hp bid27E_lower49_27_ok band27E_107 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h114 : i-j ≤ 114
  · have hj' := Rows40.cornerSplitJ (d:=112) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Small.reject hp bid27E_lower51_29_ok band27E_112 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h122 : i-j ≤ 122
  · have hj' := Rows40.cornerSplitJ (d:=115) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1040 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Small.reject hp bid27E_lower52_27_ok band27E_115 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h127 : i-j ≤ 127
  · have hj' := Rows40.cornerSplitJ (d:=123) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1080 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Small.reject hp bid27E_high990_ok band27E_123 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h137 : i-j ≤ 137
  · have hj' := Rows40.cornerSplitJ (d:=128) (t:=135) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1160 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Small.reject hp bid27E_high589_ok band27E_128 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h148 : i-j ≤ 148
  · have hj' := Rows40.cornerSplitJ (d:=138) (t:=145) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1260 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Small.reject hp bid27E_high639_ok band27E_138 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  have hj' := Rows40.cornerSplitJ (d:=149) (t:=155) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1360 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows34Small.reject hp bid27E_high992_ok band27E_149 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn

theorem below27 : Below 34 27 := by
  intro p s i j k m L β ξ c y w hp hr hs hS hn
  by_contra! hk
  have hu := below29 hp hr hs hS hn
  obtain ⟨hj,hJ,hd',_⟩ := early_limits hp hr hS (by omega) hn
  have hd : j < i := by omega
  have hc := (early_price hp hr hS hn).1
  have hg := spread960 hp hr hs hS hk hu hn
  by_cases h28 : 28 ≤ k
  · exact range28E hp hs hS hj hJ hg h28 (by omega) hd hc hn
  exact range27E hp hs hS hj hJ hg hk (by omega) hd hc hn

theorem actual27 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (18.5:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.27 := by
  have ha' : a ∈ Icc (centerLo 34) 28.75 := by
    rw [show centerLo 34 = (18.5:ℝ) by norm_num [centerLo]]
    exact ha
  have he := lift_real (by decide : 8 ≤ (34:ℕ)) (by decide : 27 ≤ (27:ℕ))
    below27 ht hp hk hi ha' ho hq hu hc
  norm_num at he ⊢
  exact he

end Wits.Gaussian.V14.Geo.OuterTrial.Rows34
