/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows34Base
public import WitsBenchmark.V14NewRapidRows34Upper63
public import WitsBenchmark.V14NewRapidRows34HarmBand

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

private theorem cell820_118 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 118 ≤ j) (hJ : j ≤ 127) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 57 ≤ k) (hK : k < 63) (_hg : spanGap i j < 820)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨36,2,42,2,47,3⟩ 34 118 := by decide +kernel
  have hU : i ≤ 175 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 49 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu163 : i ≤ 163
  · exact press (l:=145) (U:=163) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=164) (U:=175) (K:=60) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell820_128 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 128 ≤ j) (hJ : j ≤ 131) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 57 ≤ k) (hK : k < 63) (_hg : spanGap i j < 820)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨39,1,44,2,50,2⟩ 34 128 := by decide +kernel
  have hU : i ≤ 189 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 59 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu165 : i ≤ 165
  · exact press (l:=145) (U:=165) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu178 : i ≤ 178
  · exact press (l:=166) (U:=178) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu185 : i ≤ 185
  · exact press (l:=179) (U:=185) (K:=60) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=186) (U:=189) (K:=58) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell820_132 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 132 ≤ j) (hJ : j ≤ 133) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 57 ≤ k) (hK : k < 63) (_hg : spanGap i j < 820)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨39,2,45,2,50,3⟩ 34 132 := by decide +kernel
  have hU : i ≤ 190 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 58 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu166 : i ≤ 166
  · exact press (l:=145) (U:=166) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu179 : i ≤ 179
  · exact press (l:=167) (U:=179) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu186 : i ≤ 186
  · exact press (l:=180) (U:=186) (K:=62) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=187) (U:=190) (K:=60) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell820_134 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 134 ≤ j) (hJ : j ≤ 136) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 57 ≤ k) (hK : k < 63) (_hg : spanGap i j < 820)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨40,2,45,2,51,3⟩ 34 134 := by decide +kernel
  have hU : i ≤ 191 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 56 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu167 : i ≤ 167
  · exact press (l:=145) (U:=167) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu181 : i ≤ 181
  · exact press (l:=168) (U:=181) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu187 : i ≤ 187
  · exact press (l:=182) (U:=187) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu190 : i ≤ 190
  · exact press (l:=188) (U:=190) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=191) (U:=191) (K:=62) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell820_137 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 137 ≤ j) (hJ : j ≤ 137) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 57 ≤ k) (hK : k < 63) (_hg : spanGap i j < 820)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨41,1,46,2,52,2⟩ 34 137 := by decide +kernel
  have hU : i ≤ 191 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 55 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu167 : i ≤ 167
  · exact press (l:=145) (U:=167) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu181 : i ≤ 181
  · exact press (l:=168) (U:=181) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu187 : i ≤ 187
  · exact press (l:=182) (U:=187) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu189 : i ≤ 189
  · exact press (l:=188) (U:=189) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu190 : i ≤ 190
  · exact press (l:=190) (U:=190) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=191) (U:=191) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell820_138 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 138 ≤ j) (hJ : j ≤ 142) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 57 ≤ k) (hK : k < 63) (_hg : spanGap i j < 820)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨41,2,46,2,52,3⟩ 34 138 := by decide +kernel
  have hU : i ≤ 192 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 51 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu168 : i ≤ 168
  · exact press (l:=145) (U:=168) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu182 : i ≤ 182
  · exact press (l:=169) (U:=182) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu188 : i ≤ 188
  · exact press (l:=183) (U:=188) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu191 : i ≤ 191
  · exact press (l:=189) (U:=191) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=192) (U:=192) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell820_143 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 143 ≤ j) (hJ : j ≤ 147) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 57 ≤ k) (hK : k < 63) (_hg : spanGap i j < 820)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨42,2,47,2,53,3⟩ 34 143 := by decide +kernel
  have hU : i ≤ 193 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 47 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu170 : i ≤ 170
  · exact press (l:=147) (U:=170) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu184 : i ≤ 184
  · exact press (l:=171) (U:=184) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu190 : i ≤ 190
  · exact press (l:=185) (U:=190) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu192 : i ≤ 192
  · exact press (l:=191) (U:=192) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=193) (U:=193) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell820_148 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 148 ≤ j) (hJ : j ≤ 152) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 57 ≤ k) (hK : k < 63) (_hg : spanGap i j < 820)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨43,2,48,3,54,3⟩ 34 148 := by decide +kernel
  have hU : i ≤ 194 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 43 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu174 : i ≤ 174
  · exact press (l:=152) (U:=174) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu187 : i ≤ 187
  · exact press (l:=175) (U:=187) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu192 : i ≤ 192
  · exact press (l:=188) (U:=192) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=193) (U:=194) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell820_153 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 153 ≤ j) (hJ : j ≤ 159) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 57 ≤ k) (hK : k < 63) (_hg : spanGap i j < 820)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨44,2,49,3,55,3⟩ 34 153 := by decide +kernel
  have hU : i ≤ 195 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 37 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu178 : i ≤ 178
  · exact press (l:=157) (U:=178) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu189 : i ≤ 189
  · exact press (l:=179) (U:=189) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu194 : i ≤ 194
  · exact press (l:=190) (U:=194) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=195) (U:=195) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell820_160 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 160 ≤ j) (hJ : j ≤ 170) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 57 ≤ k) (hK : k < 63) (_hg : spanGap i j < 820)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨46,2,51,2,57,3⟩ 34 160 := by decide +kernel
  have hU : i ≤ 198 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 29 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu183 : i ≤ 183
  · exact press (l:=164) (U:=183) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu193 : i ≤ 193
  · exact press (l:=184) (U:=193) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu197 : i ≤ 197
  · exact press (l:=194) (U:=197) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=198) (U:=198) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell820_171 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 171 ≤ j) (hJ : j ≤ 181) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 57 ≤ k) (hK : k < 63) (_hg : spanGap i j < 820)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨48,2,53,3,59,3⟩ 34 171 := by decide +kernel
  have hU : i ≤ 200 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 20 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu190 : i ≤ 190
  · exact press (l:=175) (U:=190) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu197 : i ≤ 197
  · exact press (l:=191) (U:=197) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=198) (U:=200) (K:=63) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

theorem spread820 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s) (hS : s < 40)
    (hk : 57 ≤ k) (hK : k < 63) (hn : Necessary p false s i j k m L β ξ c y w) :
    820 ≤ spanGap i j := by
  by_contra! hg
  obtain ⟨hj,hJ,hd,_,hg',_,_⟩ := early_limits hp hr hS (by omega) hn
  have h₀ : 145 ≤ i := by unfold spanGap at hg'; omega
  have hj' : 118 ≤ j := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hl : j+1 ≤ 118 := by omega
    have hh := Nat.mul_le_mul hl hl
    omega
  by_cases h127 : j ≤ 127
  · exact cell820_118 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h131 : j ≤ 131
  · exact cell820_128 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h133 : j ≤ 133
  · exact cell820_132 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h136 : j ≤ 136
  · exact cell820_134 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h137 : j ≤ 137
  · exact cell820_137 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h142 : j ≤ 142
  · exact cell820_138 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h147 : j ≤ 147
  · exact cell820_143 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h152 : j ≤ 152
  · exact cell820_148 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h159 : j ≤ 159
  · exact cell820_153 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h170 : j ≤ 170
  · exact cell820_160 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  exact cell820_171 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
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
private def bid61E_lower41_64 : Gain.Quote := {lower41_64 with k := 62}
private theorem bid61E_lower41_64_ok : Gain.Good bid61E_lower41_64 :=
  limit_quote lower41_64_ok (k:=62) (by decide)
private theorem band61E_21 :
    Gain.Rows60Rapid.Band bid61E_lower41_64 61 21650 24275 525 700 3479 := by decide +kernel
private theorem band61E_29 :
    Gain.Rows60Rapid.Band bid61E_lower41_64 61 21700 24275 725 900 3310 := by decide +kernel
private theorem band61E_37 :
    Gain.Rows60Rapid.Band bid61E_lower41_64 61 21750 24275 925 1100 3151 := by decide +kernel
private theorem band61E_45 :
    Gain.Rows60Rapid.Band bid61E_lower41_64 61 21800 24275 1125 1250 3001 := by decide +kernel
private theorem band61E_51 :
    Gain.Rows60Rapid.Band bid61E_lower41_64 61 21850 24275 1275 1375 2894 := by decide +kernel
private theorem band61E_56 :
    Gain.Rows60Rapid.Band bid61E_lower41_64 61 21900 24275 1400 1475 2809 := by decide +kernel
private def bid61E_lower42_69 : Gain.Quote := {lower42_69 with k := 62}
private theorem bid61E_lower42_69_ok : Gain.Good bid61E_lower42_69 :=
  limit_quote lower42_69_ok (k:=62) (by decide)
private theorem band61E_60 :
    Gain.Rows60Rapid.Band bid61E_lower42_69 61 21950 24275 1500 1575 2743 := by decide +kernel
private theorem band61E_64 :
    Gain.Rows60Rapid.Band bid61E_lower42_69 61 22000 24275 1600 1650 2680 := by decide +kernel
private theorem band61E_67 :
    Gain.Rows60Rapid.Band bid61E_lower42_69 61 22025 24275 1675 1725 2633 := by decide +kernel
private def bid61E_high451 : Gain.Quote := {high451 with k := 62}
private theorem bid61E_high451_ok : Gain.Good bid61E_high451 :=
  limit_quote high451_ok (k:=62) (by decide)
private theorem band61E_70 :
    Gain.Rows60Rapid.Band bid61E_high451 61 22075 24275 1750 1950 2588 := by decide +kernel
private theorem band61E_79 :
    Gain.Rows60Rapid.Band bid61E_high451 61 22175 24275 1975 2100 2458 := by decide +kernel
private def bid61E_high51 : Gain.Quote := {high51 with k := 62}
private theorem bid61E_high51_ok : Gain.Good bid61E_high51 :=
  limit_quote high51_ok (k:=62) (by decide)
private theorem band61E_85 :
    Gain.Rows60Rapid.Band bid61E_high51 61 22275 24275 2125 2800 2377 := by decide +kernel
private theorem band61E_113 :
    Gain.Rows60Rapid.Band bid61E_high51 61 22700 24275 2825 2900 2047 := by decide +kernel

theorem range61E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 820 ≤ spanGap i j)
    (hk : 61 ≤ k) (hK : k ≤ 62) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 21 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=63) (J:=181) (Z:=21) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 116 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h28 : i-j ≤ 28
  · have hj' := Rows40.cornerSplitJ (d:=21) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61E_lower41_64_ok band61E_21 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h36 : i-j ≤ 36
  · have hj' := Rows40.cornerSplitJ (d:=29) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61E_lower41_64_ok band61E_29 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h44 : i-j ≤ 44
  · have hj' := Rows40.cornerSplitJ (d:=37) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61E_lower41_64_ok band61E_37 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h50 : i-j ≤ 50
  · have hj' := Rows40.cornerSplitJ (d:=45) (t:=132) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61E_lower41_64_ok band61E_45 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h55 : i-j ≤ 55
  · have hj' := Rows40.cornerSplitJ (d:=51) (t:=134) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61E_lower41_64_ok band61E_51 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h59 : i-j ≤ 59
  · have hj' := Rows40.cornerSplitJ (d:=56) (t:=136) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61E_lower41_64_ok band61E_56 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h63 : i-j ≤ 63
  · have hj' := Rows40.cornerSplitJ (d:=60) (t:=138) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61E_lower42_69_ok band61E_60 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h66 : i-j ≤ 66
  · have hj' := Rows40.cornerSplitJ (d:=64) (t:=140) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61E_lower42_69_ok band61E_64 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h69 : i-j ≤ 69
  · have hj' := Rows40.cornerSplitJ (d:=67) (t:=141) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61E_lower42_69_ok band61E_67 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h78 : i-j ≤ 78
  · have hj' := Rows40.cornerSplitJ (d:=70) (t:=143) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61E_high451_ok band61E_70 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h84 : i-j ≤ 84
  · have hj' := Rows40.cornerSplitJ (d:=79) (t:=147) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61E_high451_ok band61E_79 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h112 : i-j ≤ 112
  · have hj' := Rows40.cornerSplitJ (d:=85) (t:=151) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid61E_high51_ok band61E_85 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := Rows40.cornerSplitJ (d:=113) (t:=168) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid61E_high51_ok band61E_113 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid57E_lower41_64 : Gain.Quote := {lower41_64 with k := 60}
private theorem bid57E_lower41_64_ok : Gain.Good bid57E_lower41_64 :=
  limit_quote lower41_64_ok (k:=60) (by decide)
private theorem band57E_24 :
    Gain.Rows34Harm.HarmBand bid57E_lower41_64 57 21500 24275 600 700 3137 := by decide +kernel
private theorem band57E_29 :
    Gain.Rows34Harm.HarmBand bid57E_lower41_64 57 21525 24275 725 850 3021 := by decide +kernel
private theorem band57E_35 :
    Gain.Rows34Harm.HarmBand bid57E_lower41_64 57 21575 24275 875 975 2889 := by decide +kernel
private theorem band57E_40 :
    Gain.Rows34Harm.HarmBand bid57E_lower41_64 57 21600 24275 1000 1100 2784 := by decide +kernel
private theorem band57E_45 :
    Gain.Rows34Harm.HarmBand bid57E_lower41_64 57 21650 24275 1125 1200 2684 := by decide +kernel
private theorem band57E_49 :
    Gain.Rows34Harm.HarmBand bid57E_lower41_64 57 21700 24275 1225 1300 2606 := by decide +kernel
private theorem band57E_53 :
    Gain.Rows34Harm.HarmBand bid57E_lower41_64 57 21725 24275 1325 1375 2532 := by decide +kernel
private theorem band57E_56 :
    Gain.Rows34Harm.HarmBand bid57E_lower41_64 57 21750 24275 1400 1450 2478 := by decide +kernel
private theorem band57E_59 :
    Gain.Rows34Harm.HarmBand bid57E_lower41_64 57 21800 24275 1475 1500 2425 := by decide +kernel
private theorem band57E_61 :
    Gain.Rows34Harm.HarmBand bid57E_lower41_64 57 21825 24275 1525 1550 2391 := by decide +kernel
private def bid57E_lower42_69 : Gain.Quote := {lower42_69 with k := 60}
private theorem bid57E_lower42_69_ok : Gain.Good bid57E_lower42_69 :=
  limit_quote lower42_69_ok (k:=60) (by decide)
private theorem band57E_63 :
    Gain.Rows34Harm.HarmBand bid57E_lower42_69 57 21850 24275 1575 1600 2357 := by decide +kernel
private theorem band57E_65 :
    Gain.Rows34Harm.HarmBand bid57E_lower42_69 57 21875 24275 1625 1650 2324 := by decide +kernel
private theorem band57E_67 :
    Gain.Rows34Harm.HarmBand bid57E_lower42_69 57 21875 24275 1675 1700 2291 := by decide +kernel
private theorem band57E_69 :
    Gain.Rows34Harm.HarmBand bid57E_lower42_69 57 21900 24275 1725 1725 2260 := by decide +kernel
private theorem band57E_70 :
    Gain.Rows34Harm.HarmBand bid57E_lower42_69 57 21925 24275 1750 1750 2244 := by decide +kernel
private def bid57E_high451 : Gain.Quote := {high451 with k := 60}
private theorem bid57E_high451_ok : Gain.Good bid57E_high451 :=
  limit_quote high451_ok (k:=60) (by decide)
private theorem band57E_71 :
    Gain.Rows34Harm.HarmBand bid57E_high451 57 21925 24275 1775 1950 2228 := by decide +kernel
private theorem band57E_79 :
    Gain.Rows34Harm.HarmBand bid57E_high451 57 22050 24275 1975 2075 2109 := by decide +kernel
private theorem band57E_84 :
    Gain.Rows34Harm.HarmBand bid57E_high451 57 22125 24275 2100 2150 2039 := by decide +kernel
private def bid57E_high51 : Gain.Quote := {high51 with k := 60}
private theorem bid57E_high51_ok : Gain.Good bid57E_high51 :=
  limit_quote high51_ok (k:=60) (by decide)
private theorem band57E_87 :
    Gain.Rows60Rapid.Band bid57E_high51 57 22150 24275 2175 2475 2295 := by decide +kernel
private def bid57E_high50 : Gain.Quote := {high50 with k := 60}
private theorem bid57E_high50_ok : Gain.Good bid57E_high50 :=
  limit_quote high50_ok (k:=60) (by decide)
private theorem band57E_100 :
    Gain.Rows60Rapid.Band bid57E_high50 57 22350 24275 2500 3075 2137 := by decide +kernel

theorem range57E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 820 ≤ spanGap i j)
    (hk : 57 ≤ k) (hK : k ≤ 60) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 24 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=61) (J:=177) (Z:=24) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 123 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h28 : i-j ≤ 28
  · have hj' := Rows40.cornerSplitJ (d:=24) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower41_64_ok band57E_24 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h34 : i-j ≤ 34
  · have hj' := Rows40.cornerSplitJ (d:=29) (t:=121) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower41_64_ok band57E_29 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h39 : i-j ≤ 39
  · have hj' := Rows40.cornerSplitJ (d:=35) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower41_64_ok band57E_35 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h44 : i-j ≤ 44
  · have hj' := Rows40.cornerSplitJ (d:=40) (t:=124) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower41_64_ok band57E_40 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h48 : i-j ≤ 48
  · have hj' := Rows40.cornerSplitJ (d:=45) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower41_64_ok band57E_45 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h52 : i-j ≤ 52
  · have hj' := Rows40.cornerSplitJ (d:=49) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower41_64_ok band57E_49 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h55 : i-j ≤ 55
  · have hj' := Rows40.cornerSplitJ (d:=53) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower41_64_ok band57E_53 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h58 : i-j ≤ 58
  · have hj' := Rows40.cornerSplitJ (d:=56) (t:=130) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower41_64_ok band57E_56 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h60 : i-j ≤ 60
  · have hj' := Rows40.cornerSplitJ (d:=59) (t:=132) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower41_64_ok band57E_59 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h62 : i-j ≤ 62
  · have hj' := Rows40.cornerSplitJ (d:=61) (t:=133) hk (by omega) hj (by decide) hd.le hn
    have hg' : 820 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower41_64_ok band57E_61 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h64 : i-j ≤ 64
  · have hj' := Rows40.cornerSplitJ (d:=63) (t:=134) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower42_69_ok band57E_63 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h66 : i-j ≤ 66
  · have hj' := Rows40.cornerSplitJ (d:=65) (t:=135) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower42_69_ok band57E_65 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h68 : i-j ≤ 68
  · have hj' := Rows40.cornerSplitJ (d:=67) (t:=135) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower42_69_ok band57E_67 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h69 : i-j ≤ 69
  · have hj' := Rows40.cornerSplitJ (d:=69) (t:=136) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower42_69_ok band57E_69 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h70 : i-j ≤ 70
  · have hj' := Rows40.cornerSplitJ (d:=70) (t:=137) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_lower42_69_ok band57E_70 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h78 : i-j ≤ 78
  · have hj' := Rows40.cornerSplitJ (d:=71) (t:=137) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_high451_ok band57E_71 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h83 : i-j ≤ 83
  · have hj' := Rows40.cornerSplitJ (d:=79) (t:=142) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_high451_ok band57E_79 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h86 : i-j ≤ 86
  · have hj' := Rows40.cornerSplitJ (d:=84) (t:=145) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid57E_high451_ok band57E_84 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h99 : i-j ≤ 99
  · have hj' := Rows40.cornerSplitJ (d:=87) (t:=146) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1000 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid57E_high51_ok band57E_87 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := Rows40.cornerSplitJ (d:=100) (t:=154) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid57E_high50_ok band57E_100 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn

theorem below57 : Below 34 57 := by
  intro p s i j k m L β ξ c y w hp hr hs hS hn
  by_contra! hk
  have hu := below63 hp hr hs hS hn
  obtain ⟨hj,hJ,hd',_⟩ := early_limits hp hr hS (by omega) hn
  have hd : j < i := by omega
  have hc := (early_price hp hr hS hn).1
  have hg := spread820 hp hr hs hS hk hu hn
  by_cases h61 : 61 ≤ k
  · exact range61E hp hs hS hj hJ hg h61 (by omega) hd hc hn
  exact range57E hp hs hS hj hJ hg hk (by omega) hd hc hn

theorem actual57 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (18.5:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.57 := by
  have ha' : a ∈ Icc (centerLo 34) 28.75 := by
    rw [show centerLo 34 = (18.5:ℝ) by norm_num [centerLo]]
    exact ha
  have he := lift_real (by decide : 8 ≤ (34:ℕ)) (by decide : 27 ≤ (57:ℕ))
    below57 ht hp hk hi ha' ho hq hu hc
  norm_num at he ⊢
  exact he

end Wits.Gaussian.V14.Geo.OuterTrial.Rows34
