/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows34Base
public import WitsBenchmark.V14NewRapidRows34Upper32
public import WitsBenchmark.V14NewRapidRows34Thirty
public import WitsBenchmark.V14NewRapidRows34Broad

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

private theorem cell940_101 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 101 ≤ j) (hJ : j ≤ 108) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 29 ≤ k) (hK : k < 32) (_hg : spanGap i j < 940)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨33,1,38,2,44,2⟩ 34 101 := by decide +kernel
  have hU : i ≤ 203 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 96 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu178 : i ≤ 178
  · exact press (l:=145) (U:=178) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu197 : i ≤ 197
  · exact press (l:=179) (U:=197) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=198) (U:=203) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell940_109 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 109 ≤ j) (hJ : j ≤ 112) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 29 ≤ k) (hK : k < 32) (_hg : spanGap i j < 940)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨34,2,40,2,45,3⟩ 34 109 := by decide +kernel
  have hU : i ≤ 210 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 99 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu180 : i ≤ 180
  · exact press (l:=145) (U:=180) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu200 : i ≤ 200
  · exact press (l:=181) (U:=200) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu207 : i ≤ 207
  · exact press (l:=201) (U:=207) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=208) (U:=210) (K:=31) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell940_113 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 113 ≤ j) (hJ : j ≤ 117) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 29 ≤ k) (hK : k < 32) (_hg : spanGap i j < 940)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨35,2,41,2,46,3⟩ 34 113 := by decide +kernel
  have hU : i ≤ 211 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 95 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu181 : i ≤ 181
  · exact press (l:=145) (U:=181) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu201 : i ≤ 201
  · exact press (l:=182) (U:=201) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu208 : i ≤ 208
  · exact press (l:=202) (U:=208) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu210 : i ≤ 210
  · exact press (l:=209) (U:=210) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=211) (U:=211) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell940_118 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 118 ≤ j) (hJ : j ≤ 122) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 29 ≤ k) (hK : k < 32) (_hg : spanGap i j < 940)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨36,2,42,2,47,3⟩ 34 118 := by decide +kernel
  have hU : i ≤ 212 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 91 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu182 : i ≤ 182
  · exact press (l:=145) (U:=182) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu203 : i ≤ 203
  · exact press (l:=183) (U:=203) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu210 : i ≤ 210
  · exact press (l:=204) (U:=210) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=211) (U:=212) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell940_123 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 123 ≤ j) (hJ : j ≤ 127) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 29 ≤ k) (hK : k < 32) (_hg : spanGap i j < 940)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨37,2,43,2,48,3⟩ 34 123 := by decide +kernel
  have hU : i ≤ 213 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 87 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu183 : i ≤ 183
  · exact press (l:=145) (U:=183) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu204 : i ≤ 204
  · exact press (l:=184) (U:=204) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu211 : i ≤ 211
  · exact press (l:=205) (U:=211) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=212) (U:=213) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell940_128 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 128 ≤ j) (hJ : j ≤ 135) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 29 ≤ k) (hK : k < 32) (_hg : spanGap i j < 940)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨39,1,44,2,50,2⟩ 34 128 := by decide +kernel
  have hU : i ≤ 215 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 81 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu184 : i ≤ 184
  · exact press (l:=145) (U:=184) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu205 : i ≤ 205
  · exact press (l:=185) (U:=205) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu212 : i ≤ 212
  · exact press (l:=206) (U:=212) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu214 : i ≤ 214
  · exact press (l:=213) (U:=214) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=215) (U:=215) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell940_136 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 136 ≤ j) (hJ : j ≤ 145) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 29 ≤ k) (hK : k < 32) (_hg : spanGap i j < 940)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨40,2,45,3,51,3⟩ 34 136 := by decide +kernel
  have hU : i ≤ 217 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 73 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu185 : i ≤ 185
  · exact press (l:=145) (U:=185) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu207 : i ≤ 207
  · exact press (l:=186) (U:=207) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu214 : i ≤ 214
  · exact press (l:=208) (U:=214) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu216 : i ≤ 216
  · exact press (l:=215) (U:=216) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=217) (U:=217) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell940_146 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 146 ≤ j) (hJ : j ≤ 160) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 29 ≤ k) (hK : k < 32) (_hg : spanGap i j < 940)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨43,2,48,2,54,2⟩ 34 146 := by decide +kernel
  have hU : i ≤ 220 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 61 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu191 : i ≤ 191
  · exact press (l:=150) (U:=191) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu212 : i ≤ 212
  · exact press (l:=192) (U:=212) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu219 : i ≤ 219
  · exact press (l:=213) (U:=219) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=220) (U:=220) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell940_161 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 161 ≤ j) (hJ : j ≤ 181) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 29 ≤ k) (hK : k < 32) (_hg : spanGap i j < 940)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨46,2,51,3,57,3⟩ 34 161 := by decide +kernel
  have hU : i ≤ 224 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 44 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu202 : i ≤ 202
  · exact press (l:=165) (U:=202) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu218 : i ≤ 218
  · exact press (l:=203) (U:=218) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu222 : i ≤ 222
  · exact press (l:=219) (U:=222) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=223) (U:=224) (K:=32) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

theorem spread940 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s) (hS : s < 40)
    (hk : 29 ≤ k) (hK : k < 32) (hn : Necessary p false s i j k m L β ξ c y w) :
    940 ≤ spanGap i j := by
  by_contra! hg
  obtain ⟨hj,hJ,hd,_,hg',_,_⟩ := early_limits hp hr hS (by omega) hn
  have h₀ : 145 ≤ i := by unfold spanGap at hg'; omega
  have hj' : 101 ≤ j := by
    exact hj
  by_cases h108 : j ≤ 108
  · exact cell940_101 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h112 : j ≤ 112
  · exact cell940_109 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h117 : j ≤ 117
  · exact cell940_113 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h122 : j ≤ 122
  · exact cell940_118 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h127 : j ≤ 127
  · exact cell940_123 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h135 : j ≤ 135
  · exact cell940_128 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h145 : j ≤ 145
  · exact cell940_136 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h160 : j ≤ 160
  · exact cell940_146 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  exact cell940_161 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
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
private def bid31E_brief47_31_24 : Gain.Quote := {brief47_31_24 with k := 31}
private theorem bid31E_brief47_31_24_ok : Gain.Good bid31E_brief47_31_24 :=
  limit_quote brief47_31_24_ok (k:=31) (by decide)
private def grid31E_70 : Gain.Early.Band := ⟨70,32,5109,3132,0⟩
private theorem grid31E_70_ok : Gain.Early.Rows40Advanced.Raised grid31E_70 := by decide +kernel
private theorem band31E_70 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_70 bid31E_brief47_31_24 31 21025 24275 90 := by decide +kernel
private def grid31E_91 : Gain.Early.Band := ⟨91,32,5631,2842,0⟩
private theorem grid31E_91_ok : Gain.Early.Rows40Advanced.Raised grid31E_91 := by decide +kernel
private theorem band31E_91 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_91 bid31E_brief47_31_24 31 21225 24275 97 := by decide +kernel
private def grid31E_98 : Gain.Early.Band := ⟨98,32,5809,2755,0⟩
private theorem grid31E_98_ok : Gain.Early.Rows40Advanced.Raised grid31E_98 := by decide +kernel
private theorem band31E_98 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_98 bid31E_brief47_31_24 31 21350 24275 99 := by decide +kernel
private def bid31E_lower48_31 : Gain.Quote := {lower48_31 with k := 31}
private theorem bid31E_lower48_31_ok : Gain.Good bid31E_lower48_31 :=
  limit_quote lower48_31_ok (k:=31) (by decide)
private def grid31E_100 : Gain.Early.Band := ⟨100,32,5857,2732,0⟩
private theorem grid31E_100_ok : Gain.Early.Rows40Advanced.Raised grid31E_100 := by decide +kernel
private theorem band31E_100 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_100 bid31E_lower48_31 31 21400 24275 103 := by decide +kernel
private def grid31E_104 : Gain.Early.Band := ⟨104,32,5960,2685,101⟩
private theorem grid31E_104_ok : Gain.Early.Rows40Advanced.Raised grid31E_104 := by decide +kernel
private theorem band31E_104 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_104 bid31E_lower48_31 31 21500 24275 104 := by decide +kernel
private def bid31E_lower50_33 : Gain.Quote := {lower50_33 with k := 31}
private theorem bid31E_lower50_33_ok : Gain.Good bid31E_lower50_33 :=
  limit_quote lower50_33_ok (k:=31) (by decide)
private def grid31E_105 : Gain.Early.Band := ⟨105,32,5985,2674,101⟩
private theorem grid31E_105_ok : Gain.Early.Rows40Advanced.Raised grid31E_105 := by decide +kernel
private theorem band31E_105 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_105 bid31E_lower50_33 31 21500 24275 107 := by decide +kernel
private def grid31E_108 : Gain.Early.Band := ⟨108,32,6058,2642,0⟩
private theorem grid31E_108_ok : Gain.Early.Rows40Advanced.Raised grid31E_108 := by decide +kernel
private theorem band31E_108 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_108 bid31E_lower50_33 31 21575 24275 108 := by decide +kernel
private def bid31E_lower52_33 : Gain.Quote := {lower52_33 with k := 31}
private theorem bid31E_lower52_33_ok : Gain.Good bid31E_lower52_33 :=
  limit_quote lower52_33_ok (k:=31) (by decide)
private def grid31E_109 : Gain.Early.Band := ⟨109,32,6084,2630,0⟩
private theorem grid31E_109_ok : Gain.Early.Rows40Advanced.Raised grid31E_109 := by decide +kernel
private theorem band31E_109 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_109 bid31E_lower52_33 31 21600 24275 114 := by decide +kernel
private def grid31E_115 : Gain.Early.Band := ⟨115,32,6235,2567,101⟩
private theorem grid31E_115_ok : Gain.Early.Rows40Advanced.Raised grid31E_115 := by decide +kernel
private theorem band31E_115 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_115 bid31E_lower52_33 31 21725 24275 115 := by decide +kernel
private def grid31E_116 : Gain.Early.Band := ⟨116,32,6260,2556,101⟩
private theorem grid31E_116_ok : Gain.Early.Rows40Advanced.Raised grid31E_116 := by decide +kernel
private theorem band31E_116 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_116 bid31E_lower52_33 31 21750 24275 116 := by decide +kernel
private def bid31E_high556 : Gain.Quote := {high556 with k := 31}
private theorem bid31E_high556_ok : Gain.Good bid31E_high556 :=
  limit_quote high556_ok (k:=31) (by decide)
private def grid31E_117 : Gain.Early.Band := ⟨117,32,6285,2546,101⟩
private theorem grid31E_117_ok : Gain.Early.Rows40Advanced.Raised grid31E_117 := by decide +kernel
private theorem band31E_117 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_117 bid31E_high556 31 21775 24275 122 := by decide +kernel
private def bid31E_high573 : Gain.Quote := {high573 with k := 31}
private theorem bid31E_high573_ok : Gain.Good bid31E_high573 :=
  limit_quote high573_ok (k:=31) (by decide)
private def grid31E_123 : Gain.Early.Band := ⟨123,32,6432,2488,0⟩
private theorem grid31E_123_ok : Gain.Early.Rows40Advanced.Raised grid31E_123 := by decide +kernel
private theorem band31E_123 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_123 bid31E_high573 31 21900 24275 128 := by decide +kernel
private def bid31E_high596 : Gain.Quote := {high596 with k := 31}
private theorem bid31E_high596_ok : Gain.Good bid31E_high596 :=
  limit_quote high596_ok (k:=31) (by decide)
private def grid31E_129 : Gain.Early.Band := ⟨129,32,6582,2431,0⟩
private theorem grid31E_129_ok : Gain.Early.Rows40Advanced.Raised grid31E_129 := by decide +kernel
private theorem band31E_129 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_129 bid31E_high596 31 22050 24275 138 := by decide +kernel
private def bid31E_high646 : Gain.Quote := {high646 with k := 31}
private theorem bid31E_high646_ok : Gain.Good bid31E_high646 :=
  limit_quote high646_ok (k:=31) (by decide)
private def grid31E_139 : Gain.Early.Band := ⟨139,32,6831,2343,0⟩
private theorem grid31E_139_ok : Gain.Early.Rows40Advanced.Raised grid31E_139 := by decide +kernel
private theorem band31E_139 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_139 bid31E_high646 31 22275 24275 153 := by decide +kernel
private def grid31E_154 : Gain.Early.Band := ⟨154,32,7210,2220,101⟩
private theorem grid31E_154_ok : Gain.Early.Rows40Advanced.Raised grid31E_154 := by decide +kernel
private theorem band31E_154 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_154 bid31E_high646 31 22625 24275 157 := by decide +kernel
private def bid31E_high733 : Gain.Quote := {high733 with k := 31}
private theorem bid31E_high733_ok : Gain.Good bid31E_high733 :=
  limit_quote high733_ok (k:=31) (by decide)
private def grid31E_158 : Gain.Early.Band := ⟨158,32,7308,2190,0⟩
private theorem grid31E_158_ok : Gain.Early.Rows40Advanced.Raised grid31E_158 := by decide +kernel
private theorem band31E_158 :
    Gain.Rows60Rapid.FirstGrid.Region grid31E_158 bid31E_high733 31 22725 24275 160 := by decide +kernel

theorem range31E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 940 ≤ spanGap i j)
    (hk : 31 ≤ k) (hK : k ≤ 31) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 70 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=32) (J:=149) (Z:=70) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 160 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h90 : i-j ≤ 90
  · have hj' := Rows40.cornerSplitJ (d:=70) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_70_ok bid31E_brief47_31_24_ok band31E_70 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 70 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h97 : i-j ≤ 97
  · have hj' := Rows40.cornerSplitJ (d:=91) (t:=109) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_91_ok bid31E_brief47_31_24_ok band31E_91 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 91 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h99 : i-j ≤ 99
  · have hj' := Rows40.cornerSplitJ (d:=98) (t:=114) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_98_ok bid31E_brief47_31_24_ok band31E_98 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 98 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h103 : i-j ≤ 103
  · have hj' := Rows40.cornerSplitJ (d:=100) (t:=116) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_100_ok bid31E_lower48_31_ok band31E_100 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 100 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h104 : i-j ≤ 104
  · have hj' := Rows40.cornerSplitJ (d:=104) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_104_ok bid31E_lower48_31_ok band31E_104 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 104 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h107 : i-j ≤ 107
  · have hj' := Rows40.cornerSplitJ (d:=105) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_105_ok bid31E_lower50_33_ok band31E_105 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 105 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h108 : i-j ≤ 108
  · have hj' := Rows40.cornerSplitJ (d:=108) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_108_ok bid31E_lower50_33_ok band31E_108 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 108 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h114 : i-j ≤ 114
  · have hj' := Rows40.cornerSplitJ (d:=109) (t:=124) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1040 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_109_ok bid31E_lower52_33_ok band31E_109 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 109 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h115 : i-j ≤ 115
  · have hj' := Rows40.cornerSplitJ (d:=115) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1040 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_115_ok bid31E_lower52_33_ok band31E_115 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 115 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h116 : i-j ≤ 116
  · have hj' := Rows40.cornerSplitJ (d:=116) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1040 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_116_ok bid31E_lower52_33_ok band31E_116 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 116 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h122 : i-j ≤ 122
  · have hj' := Rows40.cornerSplitJ (d:=117) (t:=131) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_117_ok bid31E_high556_ok band31E_117 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 117 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h128 : i-j ≤ 128
  · have hj' := Rows40.cornerSplitJ (d:=123) (t:=136) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1140 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_123_ok bid31E_high573_ok band31E_123 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 123 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h138 : i-j ≤ 138
  · have hj' := Rows40.cornerSplitJ (d:=129) (t:=142) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1180 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_129_ok bid31E_high596_ok band31E_129 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 129 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h153 : i-j ≤ 153
  · have hj' := Rows40.cornerSplitJ (d:=139) (t:=151) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_139_ok bid31E_high646_ok band31E_139 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 139 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  by_cases h157 : i-j ≤ 157
  · have hj' := Rows40.cornerSplitJ (d:=154) (t:=165) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_154_ok bid31E_high646_ok band31E_154 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 154 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
  have hj' := Rows40.cornerSplitJ (d:=158) (t:=169) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1460 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid31E_158_ok bid31E_high733_ok band31E_158 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 158 ≤ i-j; omega) (by omega)
      hk hK (by change k < 32; omega) hn
private def bid30E_brief47_31_24 : Gain.Quote := {brief47_31_24 with k := 30}
private theorem bid30E_brief47_31_24_ok : Gain.Good bid30E_brief47_31_24 :=
  limit_quote brief47_31_24_ok (k:=30) (by decide)
private def grid30E_71 : Gain.Early.Band := ⟨71,31,5146,3110,0⟩
private theorem grid30E_71_ok : Gain.Early.Rows40Advanced.Raised grid30E_71 := by decide +kernel
private theorem band30E_71 :
    Gain.Rows60Rapid.FirstGrid.Region grid30E_71 bid30E_brief47_31_24 30 21025 24275 85 := by decide +kernel
private theorem band30E_86 :
    Gain.Rows34Thirty.Region bid30E_brief47_31_24 30 21050 24275 103 := by decide +kernel
private def bid30E_lower49_30 : Gain.Quote := {lower49_30 with k := 30}
private theorem bid30E_lower49_30_ok : Gain.Good bid30E_lower49_30 :=
  limit_quote lower49_30_ok (k:=30) (by decide)
private theorem band30E_104 :
    Gain.Rows34Thirty.Region bid30E_lower49_30 30 21450 24275 113 := by decide +kernel
private def bid30E_high991 : Gain.Quote := {high991 with k := 30}
private theorem bid30E_high991_ok : Gain.Good bid30E_high991 :=
  limit_quote high991_ok (k:=30) (by decide)
private theorem band30E_114 :
    Gain.Rows34Thirty.Region bid30E_high991 30 21675 24275 127 := by decide +kernel
private def bid30E_high596 : Gain.Quote := {high596 with k := 30}
private theorem bid30E_high596_ok : Gain.Good bid30E_high596 :=
  limit_quote high596_ok (k:=30) (by decide)
private theorem band30E_128 :
    Gain.Rows34Thirty.Region bid30E_high596 30 21975 24275 136 := by decide +kernel
private def bid30E_lower60_30 : Gain.Quote := {lower60_30 with k := 30}
private theorem bid30E_lower60_30_ok : Gain.Good bid30E_lower60_30 :=
  limit_quote lower60_30_ok (k:=30) (by decide)
private theorem band30E_137 :
    Gain.Rows34Thirty.Region bid30E_lower60_30 30 22200 24275 147 := by decide +kernel
private def bid30E_lower65_30 : Gain.Quote := {lower65_30 with k := 30}
private theorem bid30E_lower65_30_ok : Gain.Good bid30E_lower65_30 :=
  limit_quote lower65_30_ok (k:=30) (by decide)
private theorem band30E_148 :
    Gain.Rows34Thirty.Region bid30E_lower65_30 30 22450 24275 158 := by decide +kernel
private def bid30E_high733 : Gain.Quote := {high733 with k := 30}
private theorem bid30E_high733_ok : Gain.Good bid30E_high733 :=
  limit_quote high733_ok (k:=30) (by decide)
private theorem band30E_159 :
    Gain.Rows34Thirty.Region bid30E_high733 30 22700 24275 161 := by decide +kernel

theorem range30E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 940 ≤ spanGap i j)
    (hk : 30 ≤ k) (hK : k ≤ 30) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 71 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=31) (J:=148) (Z:=71) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 161 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h85 : i-j ≤ 85
  · have hj' := Rows40.cornerSplitJ (d:=71) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid30E_71_ok bid30E_brief47_31_24_ok band30E_71 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 71 ≤ i-j; omega) (by omega)
      hk hK (by change k < 31; omega) hn
  by_cases h103 : i-j ≤ 103
  · have hj' := Rows40.cornerSplitJ (d:=86) (t:=102) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Thirty.reject hp bid30E_brief47_31_24_ok band30E_86 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h113 : i-j ≤ 113
  · have hj' := Rows40.cornerSplitJ (d:=104) (t:=118) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Thirty.reject hp bid30E_lower49_30_ok band30E_104 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h127 : i-j ≤ 127
  · have hj' := Rows40.cornerSplitJ (d:=114) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1060 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Thirty.reject hp bid30E_high991_ok band30E_114 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h136 : i-j ≤ 136
  · have hj' := Rows40.cornerSplitJ (d:=128) (t:=139) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1180 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Thirty.reject hp bid30E_high596_ok band30E_128 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h147 : i-j ≤ 147
  · have hj' := Rows40.cornerSplitJ (d:=137) (t:=148) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Thirty.reject hp bid30E_lower60_30_ok band30E_137 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h158 : i-j ≤ 158
  · have hj' := Rows40.cornerSplitJ (d:=148) (t:=158) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1300 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Thirty.reject hp bid30E_lower65_30_ok band30E_148 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  have hj' := Rows40.cornerSplitJ (d:=159) (t:=168) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1460 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows34Thirty.reject hp bid30E_high733_ok band30E_159 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
private def bid29E_brief47_31_24 : Gain.Quote := {brief47_31_24 with k := 29}
private theorem bid29E_brief47_31_24_ok : Gain.Good bid29E_brief47_31_24 :=
  limit_quote brief47_31_24_ok (k:=29) (by decide)
private def grid29E_72 : Gain.Early.Band := ⟨72,30,5190,3083,0⟩
private theorem grid29E_72_ok : Gain.Early.Rows40Advanced.Raised grid29E_72 := by decide +kernel
private theorem band29E_72 :
    Gain.Rows60Rapid.FirstGrid.Region grid29E_72 bid29E_brief47_31_24 29 21025 24275 81 := by decide +kernel
private def grid29E_82 : Gain.Early.Band := ⟨82,30,5441,2941,0⟩
private theorem grid29E_82_ok : Gain.Early.Rows40Advanced.Raised grid29E_82 := by decide +kernel
private theorem band29E_82 :
    Gain.Rows60Rapid.FirstGrid.Region grid29E_82 bid29E_brief47_31_24 29 21025 24275 83 := by decide +kernel
private theorem band29E_84 :
    Gain.Rows34Broad.Region bid29E_brief47_31_24 29 21025 24275 102 := by decide +kernel
private def bid29E_lower48_30 : Gain.Quote := {lower48_30 with k := 29}
private theorem bid29E_lower48_30_ok : Gain.Good bid29E_lower48_30 :=
  limit_quote lower48_30_ok (k:=29) (by decide)
private theorem band29E_103 :
    Gain.Rows40LowCost.Region bid29E_lower48_30 29 21375 24275 108 := by decide +kernel
private def bid29E_lower51_29 : Gain.Quote := {lower51_29 with k := 29}
private theorem bid29E_lower51_29_ok : Gain.Good bid29E_lower51_29 :=
  limit_quote lower51_29_ok (k:=29) (by decide)
private theorem band29E_109 :
    Gain.Rows40LowCost.Region bid29E_lower51_29 29 21525 24275 121 := by decide +kernel
private def bid29E_high991 : Gain.Quote := {high991 with k := 29}
private theorem bid29E_high991_ok : Gain.Good bid29E_high991 :=
  limit_quote high991_ok (k:=29) (by decide)
private theorem band29E_122 :
    Gain.Rows40LowCost.Region bid29E_high991 29 21800 24275 127 := by decide +kernel
private def bid29E_high589 : Gain.Quote := {high589 with k := 29}
private theorem bid29E_high589_ok : Gain.Good bid29E_high589 :=
  limit_quote high589_ok (k:=29) (by decide)
private theorem band29E_128 :
    Gain.Rows40LowCost.Region bid29E_high589 29 21950 24275 144 := by decide +kernel
private def bid29E_lower65_30 : Gain.Quote := {lower65_30 with k := 29}
private theorem bid29E_lower65_30_ok : Gain.Good bid29E_lower65_30 :=
  limit_quote lower65_30_ok (k:=29) (by decide)
private theorem band29E_145 :
    Gain.Rows40LowCost.Region bid29E_lower65_30 29 22350 24275 157 := by decide +kernel
private def bid29E_high709 : Gain.Quote := {high709 with k := 29}
private theorem bid29E_high709_ok : Gain.Good bid29E_high709 :=
  limit_quote high709_ok (k:=29) (by decide)
private theorem band29E_158 :
    Gain.Rows40LowCost.Region bid29E_high709 29 22650 24275 162 := by decide +kernel

theorem range29E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 940 ≤ spanGap i j)
    (hk : 29 ≤ k) (hK : k ≤ 29) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 72 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=30) (J:=147) (Z:=72) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 162 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h81 : i-j ≤ 81
  · have hj' := Rows40.cornerSplitJ (d:=72) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid29E_72_ok bid29E_brief47_31_24_ok band29E_72 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 72 ≤ i-j; omega) (by omega)
      hk hK (by change k < 30; omega) hn
  by_cases h83 : i-j ≤ 83
  · have hj' := Rows40.cornerSplitJ (d:=82) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid29E_82_ok bid29E_brief47_31_24_ok band29E_82 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 82 ≤ i-j; omega) (by omega)
      hk hK (by change k < 30; omega) hn
  by_cases h102 : i-j ≤ 102
  · have hj' := Rows40.cornerSplitJ (d:=84) (t:=101) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Broad.reject hp bid29E_brief47_31_24_ok band29E_84 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h108 : i-j ≤ 108
  · have hj' := Rows40.cornerSplitJ (d:=103) (t:=115) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid29E_lower48_30_ok band29E_103 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h121 : i-j ≤ 121
  · have hj' := Rows40.cornerSplitJ (d:=109) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid29E_lower51_29_ok band29E_109 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h127 : i-j ≤ 127
  · have hj' := Rows40.cornerSplitJ (d:=122) (t:=132) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1060 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid29E_high991_ok band29E_122 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h144 : i-j ≤ 144
  · have hj' := Rows40.cornerSplitJ (d:=128) (t:=138) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1160 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid29E_high589_ok band29E_128 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  by_cases h157 : i-j ≤ 157
  · have hj' := Rows40.cornerSplitJ (d:=145) (t:=154) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1300 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows40LowCost.reject hp bid29E_lower65_30_ok band29E_145 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn
  have hj' := Rows40.cornerSplitJ (d:=158) (t:=166) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1400 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows40LowCost.reject hp bid29E_high709_ok band29E_158 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by omega) (by omega) hk hK (by omega) hn

theorem below29 : Below 34 29 := by
  intro p s i j k m L β ξ c y w hp hr hs hS hn
  by_contra! hk
  have hu := below32 hp hr hs hS hn
  obtain ⟨hj,hJ,hd',_⟩ := early_limits hp hr hS (by omega) hn
  have hd : j < i := by omega
  have hc := (early_price hp hr hS hn).1
  have hg := spread940 hp hr hs hS hk hu hn
  by_cases h31 : 31 ≤ k
  · exact range31E hp hs hS hj hJ hg h31 (by omega) hd hc hn
  by_cases h30 : 30 ≤ k
  · exact range30E hp hs hS hj hJ hg h30 (by omega) hd hc hn
  exact range29E hp hs hS hj hJ hg hk (by omega) hd hc hn

theorem actual29 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (18.5:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.29 := by
  have ha' : a ∈ Icc (centerLo 34) 28.75 := by
    rw [show centerLo 34 = (18.5:ℝ) by norm_num [centerLo]]
    exact ha
  have he := lift_real (by decide : 8 ≤ (34:ℕ)) (by decide : 27 ≤ (29:ℕ))
    below29 ht hp hk hi ha' ho hq hu hc
  norm_num at he ⊢
  exact he

end Wits.Gaussian.V14.Geo.OuterTrial.Rows34
