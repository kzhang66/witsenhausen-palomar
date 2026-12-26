/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows34Base
public import WitsBenchmark.V14NewRapidRows34Upper46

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

private theorem cell880_101 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 101 ≤ j) (hJ : j ≤ 113) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 42 ≤ k) (hK : k < 46) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨33,1,38,2,44,2⟩ 34 101 := by decide +kernel
  have hU : i ≤ 183 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 71 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu168 : i ≤ 168
  · exact press (l:=145) (U:=168) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu182 : i ≤ 182
  · exact press (l:=169) (U:=182) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=183) (U:=183) (K:=43) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell880_114 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 114 ≤ j) (hJ : j ≤ 117) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 42 ≤ k) (hK : k < 46) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨36,1,41,2,47,2⟩ 34 114 := by decide +kernel
  have hU : i ≤ 193 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 77 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu171 : i ≤ 171
  · exact press (l:=145) (U:=171) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu187 : i ≤ 187
  · exact press (l:=172) (U:=187) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=188) (U:=193) (K:=45) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell880_118 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 118 ≤ j) (hJ : j ≤ 120) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 42 ≤ k) (hK : k < 46) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨36,2,42,2,47,3⟩ 34 118 := by decide +kernel
  have hU : i ≤ 200 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 81 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu173 : i ≤ 173
  · exact press (l:=145) (U:=173) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu189 : i ≤ 189
  · exact press (l:=174) (U:=189) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu195 : i ≤ 195
  · exact press (l:=190) (U:=195) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu198 : i ≤ 198
  · exact press (l:=196) (U:=198) (K:=45) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=199) (U:=200) (K:=43) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell880_121 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 121 ≤ j) (hJ : j ≤ 123) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 42 ≤ k) (hK : k < 46) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨37,2,42,2,48,3⟩ 34 121 := by decide +kernel
  have hU : i ≤ 200 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 78 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu174 : i ≤ 174
  · exact press (l:=145) (U:=174) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu190 : i ≤ 190
  · exact press (l:=175) (U:=190) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu197 : i ≤ 197
  · exact press (l:=191) (U:=197) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu199 : i ≤ 199
  · exact press (l:=198) (U:=199) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=200) (U:=200) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell880_124 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 124 ≤ j) (hJ : j ≤ 124) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 42 ≤ k) (hK : k < 46) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨38,1,43,2,49,2⟩ 34 124 := by decide +kernel
  have hU : i ≤ 200 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 77 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu174 : i ≤ 174
  · exact press (l:=145) (U:=174) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu190 : i ≤ 190
  · exact press (l:=175) (U:=190) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu197 : i ≤ 197
  · exact press (l:=191) (U:=197) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu199 : i ≤ 199
  · exact press (l:=198) (U:=199) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=200) (U:=200) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell880_125 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 125 ≤ j) (hJ : j ≤ 128) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 42 ≤ k) (hK : k < 46) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨38,2,43,2,49,3⟩ 34 125 := by decide +kernel
  have hU : i ≤ 201 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 74 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu175 : i ≤ 175
  · exact press (l:=145) (U:=175) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu192 : i ≤ 192
  · exact press (l:=176) (U:=192) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu198 : i ≤ 198
  · exact press (l:=193) (U:=198) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu200 : i ≤ 200
  · exact press (l:=199) (U:=200) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=201) (U:=201) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell880_129 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 129 ≤ j) (hJ : j ≤ 133) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 42 ≤ k) (hK : k < 46) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨39,2,44,2,50,3⟩ 34 129 := by decide +kernel
  have hU : i ≤ 202 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 70 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu175 : i ≤ 175
  · exact press (l:=145) (U:=175) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu193 : i ≤ 193
  · exact press (l:=176) (U:=193) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu200 : i ≤ 200
  · exact press (l:=194) (U:=200) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=201) (U:=202) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell880_134 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 134 ≤ j) (hJ : j ≤ 140) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 42 ≤ k) (hK : k < 46) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨40,2,45,2,51,3⟩ 34 134 := by decide +kernel
  have hU : i ≤ 204 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 65 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu176 : i ≤ 176
  · exact press (l:=145) (U:=176) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu194 : i ≤ 194
  · exact press (l:=177) (U:=194) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu201 : i ≤ 201
  · exact press (l:=195) (U:=201) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu203 : i ≤ 203
  · exact press (l:=202) (U:=203) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=204) (U:=204) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell880_141 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 141 ≤ j) (hJ : j ≤ 147) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 42 ≤ k) (hK : k < 46) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨41,2,47,2,52,3⟩ 34 141 := by decide +kernel
  have hU : i ≤ 205 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 59 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu177 : i ≤ 177
  · exact press (l:=145) (U:=177) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu195 : i ≤ 195
  · exact press (l:=178) (U:=195) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu202 : i ≤ 202
  · exact press (l:=196) (U:=202) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu204 : i ≤ 204
  · exact press (l:=203) (U:=204) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=205) (U:=205) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell880_148 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 148 ≤ j) (hJ : j ≤ 156) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 42 ≤ k) (hK : k < 46) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨43,2,48,3,54,3⟩ 34 148 := by decide +kernel
  have hU : i ≤ 207 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 52 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu183 : i ≤ 183
  · exact press (l:=152) (U:=183) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu199 : i ≤ 199
  · exact press (l:=184) (U:=199) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu205 : i ≤ 205
  · exact press (l:=200) (U:=205) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=206) (U:=207) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell880_157 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 157 ≤ j) (hJ : j ≤ 169) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 42 ≤ k) (hK : k < 46) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨45,2,50,3,56,3⟩ 34 157 := by decide +kernel
  have hU : i ≤ 209 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 41 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu190 : i ≤ 190
  · exact press (l:=161) (U:=190) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu203 : i ≤ 203
  · exact press (l:=191) (U:=203) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu208 : i ≤ 208
  · exact press (l:=204) (U:=208) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=209) (U:=209) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell880_170 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 170 ≤ j) (hJ : j ≤ 181) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 42 ≤ k) (hK : k < 46) (_hg : spanGap i j < 880)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨48,2,53,3,59,3⟩ 34 170 := by decide +kernel
  have hU : i ≤ 212 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 32 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu199 : i ≤ 199
  · exact press (l:=174) (U:=199) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu209 : i ≤ 209
  · exact press (l:=200) (U:=209) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=210) (U:=212) (K:=46) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

theorem spread880 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s) (hS : s < 40)
    (hk : 42 ≤ k) (hK : k < 46) (hn : Necessary p false s i j k m L β ξ c y w) :
    880 ≤ spanGap i j := by
  by_contra! hg
  obtain ⟨hj,hJ,hd,_,hg',_,_⟩ := early_limits hp hr hS (by omega) hn
  have h₀ : 145 ≤ i := by unfold spanGap at hg'; omega
  have hj' : 101 ≤ j := by
    exact hj
  by_cases h113 : j ≤ 113
  · exact cell880_101 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h117 : j ≤ 117
  · exact cell880_114 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h120 : j ≤ 120
  · exact cell880_118 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h123 : j ≤ 123
  · exact cell880_121 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h124 : j ≤ 124
  · exact cell880_124 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h128 : j ≤ 128
  · exact cell880_125 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h133 : j ≤ 133
  · exact cell880_129 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h140 : j ≤ 140
  · exact cell880_134 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h147 : j ≤ 147
  · exact cell880_141 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h156 : j ≤ 156
  · exact cell880_148 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h169 : j ≤ 169
  · exact cell880_157 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  exact cell880_170 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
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
private def bid45E_lower44_49 : Gain.Quote := {lower44_49 with k := 45}
private theorem bid45E_lower44_49_ok : Gain.Good bid45E_lower44_49 :=
  limit_quote lower44_49_ok (k:=45) (by decide)
private theorem band45E_48 :
    Gain.Rows34Harm.HarmBand bid45E_lower44_49 45 21175 24275 1200 1500 2025 := by decide +kernel
private theorem band45E_61 :
    Gain.Rows34Harm.HarmBand bid45E_lower44_49 45 21325 24275 1525 1750 1809 := by decide +kernel
private theorem band45E_71 :
    Gain.Rows34Harm.HarmBand bid45E_lower44_49 45 21475 24275 1775 1925 1664 := by decide +kernel
private theorem band45E_78 :
    Gain.Rows34Harm.HarmBand bid45E_lower44_49 45 21575 24275 1950 2050 1572 := by decide +kernel
private def bid45E_lower45_49 : Gain.Quote := {lower45_49 with k := 45}
private theorem bid45E_lower45_49_ok : Gain.Good bid45E_lower45_49 :=
  limit_quote lower45_49_ok (k:=45) (by decide)
private theorem band45E_83 :
    Gain.Rows34Harm.HarmBand bid45E_lower45_49 45 21650 24275 2075 2200 1511 := by decide +kernel
private def bid45E_lower47_50 : Gain.Quote := {lower47_50 with k := 45}
private theorem bid45E_lower47_50_ok : Gain.Good bid45E_lower47_50 :=
  limit_quote lower47_50_ok (k:=45) (by decide)
private theorem band45E_89 :
    Gain.Rows34Harm.HarmBand bid45E_lower47_50 45 21750 24275 2225 2450 1442 := by decide +kernel
private def bid45E_high983 : Gain.Quote := {high983 with k := 45}
private theorem bid45E_high983_ok : Gain.Good bid45E_high983 :=
  limit_quote high983_ok (k:=45) (by decide)
private theorem band45E_99 :
    Gain.Rows34Harm.HarmBand bid45E_high983 45 21925 24275 2475 2975 1338 := by decide +kernel
private def bid45E_high600 : Gain.Quote := {high600 with k := 45}
private theorem bid45E_high600_ok : Gain.Good bid45E_high600 :=
  limit_quote high600_ok (k:=45) (by decide)
private theorem band45E_120 :
    Gain.Rows60Rapid.Band bid45E_high600 45 22325 24275 3000 3125 1528 := by decide +kernel
private theorem band45E_126 :
    Gain.Rows60Rapid.Band bid45E_high600 45 22450 24275 3150 3275 1479 := by decide +kernel
private def bid45E_high640 : Gain.Quote := {high640 with k := 45}
private theorem bid45E_high640_ok : Gain.Good bid45E_high640 :=
  limit_quote high640_ok (k:=45) (by decide)
private theorem band45E_132 :
    Gain.Rows60Rapid.Band bid45E_high640 45 22575 24275 3300 3525 1432 := by decide +kernel

theorem range45E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 880 ≤ spanGap i j)
    (hk : 45 ≤ k) (hK : k ≤ 45) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 48 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=46) (J:=162) (Z:=48) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 141 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h60 : i-j ≤ 60
  · have hj' := Rows40.cornerSplitJ (d:=48) (t:=107) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid45E_lower44_49_ok band45E_48 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h70 : i-j ≤ 70
  · have hj' := Rows40.cornerSplitJ (d:=61) (t:=113) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid45E_lower44_49_ok band45E_61 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h77 : i-j ≤ 77
  · have hj' := Rows40.cornerSplitJ (d:=71) (t:=119) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid45E_lower44_49_ok band45E_71 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h82 : i-j ≤ 82
  · have hj' := Rows40.cornerSplitJ (d:=78) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid45E_lower44_49_ok band45E_78 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h88 : i-j ≤ 88
  · have hj' := Rows40.cornerSplitJ (d:=83) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid45E_lower45_49_ok band45E_83 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h98 : i-j ≤ 98
  · have hj' := Rows40.cornerSplitJ (d:=89) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid45E_lower47_50_ok band45E_89 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h119 : i-j ≤ 119
  · have hj' := Rows40.cornerSplitJ (d:=99) (t:=137) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid45E_high983_ok band45E_99 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h125 : i-j ≤ 125
  · have hj' := Rows40.cornerSplitJ (d:=120) (t:=153) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid45E_high600_ok band45E_120 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h131 : i-j ≤ 131
  · have hj' := Rows40.cornerSplitJ (d:=126) (t:=158) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid45E_high600_ok band45E_126 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := Rows40.cornerSplitJ (d:=132) (t:=163) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1280 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid45E_high640_ok band45E_132 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid43E_brief44_44_40 : Gain.Quote := {brief44_44_40 with k := 44}
private theorem bid43E_brief44_44_40_ok : Gain.Good bid43E_brief44_44_40 :=
  limit_quote brief44_44_40_ok (k:=44) (by decide)
private theorem band43E_49 :
    Gain.Rows34Harm.HarmBand bid43E_brief44_44_40 43 21075 24275 1225 1450 1963 := by decide +kernel
private theorem band43E_59 :
    Gain.Rows34Harm.HarmBand bid43E_brief44_44_40 43 21225 24275 1475 1675 1797 := by decide +kernel
private theorem band43E_68 :
    Gain.Rows34Harm.HarmBand bid43E_brief44_44_40 43 21350 24275 1700 1825 1664 := by decide +kernel
private theorem band43E_74 :
    Gain.Rows34Harm.HarmBand bid43E_brief44_44_40 43 21425 24275 1850 1925 1582 := by decide +kernel
private theorem band43E_78 :
    Gain.Rows34Harm.HarmBand bid43E_brief44_44_40 43 21500 24275 1950 2000 1531 := by decide +kernel
private theorem band43E_81 :
    Gain.Rows34Harm.HarmBand bid43E_brief44_44_40 43 21550 24275 2025 2050 1495 := by decide +kernel
private def bid43E_lower45_44 : Gain.Quote := {lower45_44 with k := 44}
private theorem bid43E_lower45_44_ok : Gain.Good bid43E_lower45_44 :=
  limit_quote lower45_44_ok (k:=44) (by decide)
private theorem band43E_83 :
    Gain.Rows34Harm.HarmBand bid43E_lower45_44 43 21575 24275 2075 2175 1471 := by decide +kernel
private def bid43E_lower47_50 : Gain.Quote := {lower47_50 with k := 44}
private theorem bid43E_lower47_50_ok : Gain.Good bid43E_lower47_50 :=
  limit_quote lower47_50_ok (k:=44) (by decide)
private theorem band43E_88 :
    Gain.Rows34Harm.HarmBand bid43E_lower47_50 43 21675 24275 2200 2275 1415 := by decide +kernel
private def bid43E_lower48_44 : Gain.Quote := {lower48_44 with k := 44}
private theorem bid43E_lower48_44_ok : Gain.Good bid43E_lower48_44 :=
  limit_quote lower48_44_ok (k:=44) (by decide)
private theorem band43E_92 :
    Gain.Rows34Harm.HarmBand bid43E_lower48_44 43 21725 24275 2300 2525 1372 := by decide +kernel
private def bid43E_high983 : Gain.Quote := {high983 with k := 44}
private theorem bid43E_high983_ok : Gain.Good bid43E_high983 :=
  limit_quote high983_ok (k:=44) (by decide)
private theorem band43E_102 :
    Gain.Rows34Harm.HarmBand bid43E_high983 43 21925 24275 2550 2800 1300 := by decide +kernel
private def bid43E_high550 : Gain.Quote := {high550 with k := 44}
private theorem bid43E_high550_ok : Gain.Good bid43E_high550 :=
  limit_quote high550_ok (k:=44) (by decide)
private theorem band43E_113 :
    Gain.Rows34Harm.HarmBand bid43E_high550 43 22125 24275 2825 3100 1300 := by decide +kernel
private def bid43E_lower60_44 : Gain.Quote := {lower60_44 with k := 44}
private theorem bid43E_lower60_44_ok : Gain.Good bid43E_lower60_44 :=
  limit_quote lower60_44_ok (k:=44) (by decide)
private def grid43E_125 : Gain.Early.Band := ⟨125,45,4862,3291,48145449⟩
private theorem grid43E_125_ok : Gain.Early.Rows40Advanced.Raised grid43E_125 := by decide +kernel
private theorem band43E_125 :
    Gain.Rows60Rapid.FirstGrid.Region grid43E_125 bid43E_lower60_44 43 22375 24275 139 := by decide +kernel
private def grid43E_140 : Gain.Early.Band := ⟨140,45,5525,2896,41675577⟩
private theorem grid43E_140_ok : Gain.Early.Rows40Advanced.Raised grid43E_140 := by decide +kernel
private theorem band43E_140 :
    Gain.Rows60Rapid.FirstGrid.Region grid43E_140 bid43E_lower60_44 43 22675 24275 144 := by decide +kernel

theorem range43E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 880 ≤ spanGap i j)
    (hk : 43 ≤ k) (hK : k ≤ 44) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 49 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=45) (J:=161) (Z:=49) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 144 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h58 : i-j ≤ 58
  · have hj' := Rows40.cornerSplitJ (d:=49) (t:=103) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid43E_brief44_44_40_ok band43E_49 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h67 : i-j ≤ 67
  · have hj' := Rows40.cornerSplitJ (d:=59) (t:=109) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid43E_brief44_44_40_ok band43E_59 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h73 : i-j ≤ 73
  · have hj' := Rows40.cornerSplitJ (d:=68) (t:=114) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid43E_brief44_44_40_ok band43E_68 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h77 : i-j ≤ 77
  · have hj' := Rows40.cornerSplitJ (d:=74) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid43E_brief44_44_40_ok band43E_74 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h80 : i-j ≤ 80
  · have hj' := Rows40.cornerSplitJ (d:=78) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid43E_brief44_44_40_ok band43E_78 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h82 : i-j ≤ 82
  · have hj' := Rows40.cornerSplitJ (d:=81) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid43E_brief44_44_40_ok band43E_81 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h87 : i-j ≤ 87
  · have hj' := Rows40.cornerSplitJ (d:=83) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid43E_lower45_44_ok band43E_83 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h91 : i-j ≤ 91
  · have hj' := Rows40.cornerSplitJ (d:=88) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 940 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid43E_lower47_50_ok band43E_88 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h101 : i-j ≤ 101
  · have hj' := Rows40.cornerSplitJ (d:=92) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid43E_lower48_44_ok band43E_92 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h112 : i-j ≤ 112
  · have hj' := Rows40.cornerSplitJ (d:=102) (t:=137) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid43E_high983_ok band43E_102 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h124 : i-j ≤ 124
  · have hj' := Rows40.cornerSplitJ (d:=113) (t:=145) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid43E_high550_ok band43E_113 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h139 : i-j ≤ 139
  · have hj' := Rows40.cornerSplitJ (d:=125) (t:=155) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid43E_125_ok bid43E_lower60_44_ok band43E_125 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 125 ≤ i-j; omega) (by omega)
      hk hK (by change k < 45; omega) hn
  have hj' := Rows40.cornerSplitJ (d:=140) (t:=167) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid43E_140_ok bid43E_lower60_44_ok band43E_140 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 140 ≤ i-j; omega) (by omega)
      hk hK (by change k < 45; omega) hn
private def bid42E_brief44_43_40 : Gain.Quote := {brief44_43_40 with k := 42}
private theorem bid42E_brief44_43_40_ok : Gain.Good bid42E_brief44_43_40 :=
  limit_quote brief44_43_40_ok (k:=42) (by decide)
private theorem band42E_51 :
    Gain.Rows34Harm.HarmBand bid42E_brief44_43_40 42 21050 24275 1275 1500 1838 := by decide +kernel
private theorem band42E_61 :
    Gain.Rows34Harm.HarmBand bid42E_brief44_43_40 42 21200 24275 1525 1725 1678 := by decide +kernel
private theorem band42E_70 :
    Gain.Rows34Harm.HarmBand bid42E_brief44_43_40 42 21325 24275 1750 1875 1551 := by decide +kernel
private theorem band42E_76 :
    Gain.Rows34Harm.HarmBand bid42E_brief44_43_40 42 21425 24275 1900 1975 1474 := by decide +kernel
private theorem band42E_80 :
    Gain.Rows34Harm.HarmBand bid42E_brief44_43_40 42 21500 24275 2000 2025 1425 := by decide +kernel
private theorem band42E_82 :
    Gain.Rows34Harm.HarmBand bid42E_brief44_43_40 42 21525 24275 2050 2075 1402 := by decide +kernel
private def bid42E_lower45_44 : Gain.Quote := {lower45_44 with k := 42}
private theorem bid42E_lower45_44_ok : Gain.Good bid42E_lower45_44 :=
  limit_quote lower45_44_ok (k:=42) (by decide)
private theorem band42E_84 :
    Gain.Rows34Harm.HarmBand bid42E_lower45_44 42 21550 24275 2100 2150 1379 := by decide +kernel
private def bid42E_lower46_42 : Gain.Quote := {lower46_42 with k := 42}
private theorem bid42E_lower46_42_ok : Gain.Good bid42E_lower46_42 :=
  limit_quote lower46_42_ok (k:=42) (by decide)
private theorem band42E_87 :
    Gain.Rows34Harm.HarmBand bid42E_lower46_42 42 21600 24275 2175 2350 1347 := by decide +kernel
private def bid42E_lower48_44 : Gain.Quote := {lower48_44 with k := 42}
private theorem bid42E_lower48_44_ok : Gain.Good bid42E_lower48_44 :=
  limit_quote lower48_44_ok (k:=42) (by decide)
private theorem band42E_95 :
    Gain.Rows34Harm.HarmBand bid42E_lower48_44 42 21750 24275 2375 2500 1300 := by decide +kernel
private def bid42E_high994 : Gain.Quote := {high994 with k := 42}
private theorem bid42E_high994_ok : Gain.Good bid42E_high994 :=
  limit_quote high994_ok (k:=42) (by decide)
private def grid42E_101 : Gain.Early.Band := ⟨101,43,4856,3295,39636490⟩
private theorem grid42E_101_ok : Gain.Early.Rows40Advanced.Raised grid42E_101 := by decide +kernel
private theorem band42E_101 :
    Gain.Rows60Rapid.FirstGrid.Region grid42E_101 bid42E_high994 42 21850 24275 118 := by decide +kernel
private def bid42E_high550 : Gain.Quote := {high550 with k := 42}
private theorem bid42E_high550_ok : Gain.Good bid42E_high550 :=
  limit_quote high550_ok (k:=42) (by decide)
private def grid42E_119 : Gain.Early.Band := ⟨119,43,5770,2773,33497661⟩
private theorem grid42E_119_ok : Gain.Early.Rows40Advanced.Raised grid42E_119 := by decide +kernel
private theorem band42E_119 :
    Gain.Rows60Rapid.FirstGrid.Region grid42E_119 bid42E_high550 42 22200 24275 138 := by decide +kernel
private def bid42E_lower60_44 : Gain.Quote := {lower60_44 with k := 42}
private theorem bid42E_lower60_44_ok : Gain.Good bid42E_lower60_44 :=
  limit_quote lower60_44_ok (k:=42) (by decide)
private def grid42E_139 : Gain.Early.Band := ⟨139,43,6689,2392,29157584⟩
private theorem grid42E_139_ok : Gain.Early.Rows40Advanced.Raised grid42E_139 := by decide +kernel
private theorem band42E_139 :
    Gain.Rows60Rapid.FirstGrid.Region grid42E_139 bid42E_lower60_44 42 22625 24275 145 := by decide +kernel

theorem range42E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 880 ≤ spanGap i j)
    (hk : 42 ≤ k) (hK : k ≤ 42) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 51 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=43) (J:=158) (Z:=51) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 145 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h60 : i-j ≤ 60
  · have hj' := Rows40.cornerSplitJ (d:=51) (t:=102) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid42E_brief44_43_40_ok band42E_51 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h69 : i-j ≤ 69
  · have hj' := Rows40.cornerSplitJ (d:=61) (t:=108) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid42E_brief44_43_40_ok band42E_61 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h75 : i-j ≤ 75
  · have hj' := Rows40.cornerSplitJ (d:=70) (t:=113) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid42E_brief44_43_40_ok band42E_70 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h79 : i-j ≤ 79
  · have hj' := Rows40.cornerSplitJ (d:=76) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid42E_brief44_43_40_ok band42E_76 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h81 : i-j ≤ 81
  · have hj' := Rows40.cornerSplitJ (d:=80) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid42E_brief44_43_40_ok band42E_80 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h83 : i-j ≤ 83
  · have hj' := Rows40.cornerSplitJ (d:=82) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid42E_brief44_43_40_ok band42E_82 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h86 : i-j ≤ 86
  · have hj' := Rows40.cornerSplitJ (d:=84) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid42E_lower45_44_ok band42E_84 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h94 : i-j ≤ 94
  · have hj' := Rows40.cornerSplitJ (d:=87) (t:=124) hk (by omega) hj (by decide) hd.le hn
    have hg' : 920 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid42E_lower46_42_ok band42E_87 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h100 : i-j ≤ 100
  · have hj' := Rows40.cornerSplitJ (d:=95) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid42E_lower48_44_ok band42E_95 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h118 : i-j ≤ 118
  · have hj' := Rows40.cornerSplitJ (d:=101) (t:=134) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1020 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid42E_101_ok bid42E_high994_ok band42E_101 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 101 ≤ i-j; omega) (by omega)
      hk hK (by change k < 43; omega) hn
  by_cases h138 : i-j ≤ 138
  · have hj' := Rows40.cornerSplitJ (d:=119) (t:=148) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid42E_119_ok bid42E_high550_ok band42E_119 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 119 ≤ i-j; omega) (by omega)
      hk hK (by change k < 43; omega) hn
  have hj' := Rows40.cornerSplitJ (d:=139) (t:=165) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.FirstGrid.Rows40Advanced.reject_raised hp grid42E_139_ok bid42E_lower60_44_ok band42E_139 hg' (by omega) hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by change 139 ≤ i-j; omega) (by omega)
      hk hK (by change k < 43; omega) hn

theorem below42 : Below 34 42 := by
  intro p s i j k m L β ξ c y w hp hr hs hS hn
  by_contra! hk
  have hu := below46 hp hr hs hS hn
  obtain ⟨hj,hJ,hd',_⟩ := early_limits hp hr hS (by omega) hn
  have hd : j < i := by omega
  have hc := (early_price hp hr hS hn).1
  have hg := spread880 hp hr hs hS hk hu hn
  by_cases h45 : 45 ≤ k
  · exact range45E hp hs hS hj hJ hg h45 (by omega) hd hc hn
  by_cases h43 : 43 ≤ k
  · exact range43E hp hs hS hj hJ hg h43 (by omega) hd hc hn
  exact range42E hp hs hS hj hJ hg hk (by omega) hd hc hn

theorem actual42 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (18.5:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.42 := by
  have ha' : a ∈ Icc (centerLo 34) 28.75 := by
    rw [show centerLo 34 = (18.5:ℝ) by norm_num [centerLo]]
    exact ha
  have he := lift_real (by decide : 8 ≤ (34:ℕ)) (by decide : 27 ≤ (42:ℕ))
    below42 ht hp hk hi ha' ho hq hu hc
  norm_num at he ⊢
  exact he

end Wits.Gaussian.V14.Geo.OuterTrial.Rows34
