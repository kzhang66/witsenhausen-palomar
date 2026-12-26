/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows34Base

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

private theorem cell800_128 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 128 ≤ j) (hJ : j ≤ 134) (hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 63 ≤ k) (hK : k < 70) (_hg : spanGap i j < 800)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨39,1,44,2,50,2⟩ 34 128 := by decide +kernel
  have hU : i ≤ 176 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 43 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu162 : i ≤ 162
  · exact press (l:=145) (U:=162) (K:=68) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu174 : i ≤ 174
  · exact press (l:=163) (U:=174) (K:=66) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=175) (U:=176) (K:=64) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell800_135 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 135 ≤ j) (hJ : j ≤ 138) (hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 63 ≤ k) (hK : k < 70) (_hg : spanGap i j < 800)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨40,2,45,3,51,3⟩ 34 135 := by decide +kernel
  have hU : i ≤ 187 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 50 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu164 : i ≤ 164
  · exact press (l:=145) (U:=164) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu176 : i ≤ 176
  · exact press (l:=165) (U:=176) (K:=69) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu183 : i ≤ 183
  · exact press (l:=177) (U:=183) (K:=67) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu186 : i ≤ 186
  · exact press (l:=184) (U:=186) (K:=66) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=187) (U:=187) (K:=65) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell800_139 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 139 ≤ j) (hJ : j ≤ 142) (hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 63 ≤ k) (hK : k < 70) (_hg : spanGap i j < 800)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨41,2,46,2,52,3⟩ 34 139 := by decide +kernel
  have hU : i ≤ 188 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 47 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu165 : i ≤ 165
  · exact press (l:=145) (U:=165) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu177 : i ≤ 177
  · exact press (l:=166) (U:=177) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu183 : i ≤ 183
  · exact press (l:=178) (U:=183) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu186 : i ≤ 186
  · exact press (l:=184) (U:=186) (K:=69) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu187 : i ≤ 187
  · exact press (l:=187) (U:=187) (K:=69) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=188) (U:=188) (K:=68) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell800_143 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 143 ≤ j) (hJ : j ≤ 145) (hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 63 ≤ k) (hK : k < 70) (_hg : spanGap i j < 800)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨42,2,47,2,53,3⟩ 34 143 := by decide +kernel
  have hU : i ≤ 189 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 45 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu167 : i ≤ 167
  · exact press (l:=147) (U:=167) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu180 : i ≤ 180
  · exact press (l:=168) (U:=180) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu185 : i ≤ 185
  · exact press (l:=181) (U:=185) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu187 : i ≤ 187
  · exact press (l:=186) (U:=187) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu188 : i ≤ 188
  · exact press (l:=188) (U:=188) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=189) (U:=189) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell800_146 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 146 ≤ j) (hJ : j ≤ 152) (hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 63 ≤ k) (hK : k < 70) (_hg : spanGap i j < 800)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨43,2,48,2,54,2⟩ 34 146 := by decide +kernel
  have hU : i ≤ 190 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 39 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu170 : i ≤ 170
  · exact press (l:=150) (U:=170) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu182 : i ≤ 182
  · exact press (l:=171) (U:=182) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu187 : i ≤ 187
  · exact press (l:=183) (U:=187) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu189 : i ≤ 189
  · exact press (l:=188) (U:=189) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=190) (U:=190) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell800_153 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 153 ≤ j) (hJ : j ≤ 157) (hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 63 ≤ k) (hK : k < 70) (_hg : spanGap i j < 800)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨44,2,49,3,55,3⟩ 34 153 := by decide +kernel
  have hU : i ≤ 191 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 35 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu175 : i ≤ 175
  · exact press (l:=157) (U:=175) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu185 : i ≤ 185
  · exact press (l:=176) (U:=185) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu189 : i ≤ 189
  · exact press (l:=186) (U:=189) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=190) (U:=191) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell800_158 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 158 ≤ j) (hJ : j ≤ 162) (hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 63 ≤ k) (hK : k < 70) (_hg : spanGap i j < 800)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨45,2,50,3,56,3⟩ 34 158 := by decide +kernel
  have hU : i ≤ 192 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 31 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu179 : i ≤ 179
  · exact press (l:=162) (U:=179) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu187 : i ≤ 187
  · exact press (l:=180) (U:=187) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu191 : i ≤ 191
  · exact press (l:=188) (U:=191) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=192) (U:=192) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell800_163 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 163 ≤ j) (hJ : j ≤ 169) (hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 63 ≤ k) (hK : k < 70) (_hg : spanGap i j < 800)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨46,2,51,3,57,3⟩ 34 163 := by decide +kernel
  have hU : i ≤ 193 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 25 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu182 : i ≤ 182
  · exact press (l:=167) (U:=182) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu189 : i ≤ 189
  · exact press (l:=183) (U:=189) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu192 : i ≤ 192
  · exact press (l:=190) (U:=192) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=193) (U:=193) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell800_170 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 170 ≤ j) (hJ : j ≤ 181) (hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 63 ≤ k) (hK : k < 70) (_hg : spanGap i j < 800)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨48,2,53,3,59,3⟩ 34 170 := by decide +kernel
  have hU : i ≤ 196 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 16 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu187 : i ≤ 187
  · exact press (l:=174) (U:=187) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu193 : i ≤ 193
  · exact press (l:=188) (U:=193) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu195 : i ≤ 195
  · exact press (l:=194) (U:=195) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=196) (U:=196) (K:=70) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

theorem spread800 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s) (hS : s < 40)
    (hk : 63 ≤ k) (hK : k < 70) (hn : Necessary p false s i j k m L β ξ c y w) :
    800 ≤ spanGap i j := by
  by_contra! hg
  obtain ⟨hj,hJ,hd,_,hg',_,_⟩ := early_limits hp hr hS (by omega) hn
  have h₀ : 145 ≤ i := by unfold spanGap at hg'; omega
  have hj' : 128 ≤ j := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hl : j+1 ≤ 128 := by omega
    have hh := Nat.mul_le_mul hl hl
    omega
  by_cases h134 : j ≤ 134
  · exact cell800_128 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h138 : j ≤ 138
  · exact cell800_135 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h142 : j ≤ 142
  · exact cell800_139 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h145 : j ≤ 145
  · exact cell800_143 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h152 : j ≤ 152
  · exact cell800_146 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h157 : j ≤ 157
  · exact cell800_153 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h162 : j ≤ 162
  · exact cell800_158 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h169 : j ≤ 169
  · exact cell800_163 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  exact cell800_170 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
end Wits.Gaussian.V14.Geo.OuterTrial.Rows34
