/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows34Base
public import WitsBenchmark.V14NewRapidRows34Upper57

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

private theorem cell840_107 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 107 ≤ j) (hJ : j ≤ 119) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 51 ≤ k) (hK : k < 57) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨34,2,39,2,45,3⟩ 34 107 := by decide +kernel
  have hU : i ≤ 171 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 53 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu164 : i ≤ 164
  · exact press (l:=145) (U:=164) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=165) (U:=171) (K:=53) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell840_120 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 120 ≤ j) (hJ : j ≤ 126) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 51 ≤ k) (hK : k < 57) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨37,2,42,2,48,2⟩ 34 120 := by decide +kernel
  have hU : i ≤ 193 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 68 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu167 : i ≤ 167
  · exact press (l:=145) (U:=167) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu181 : i ≤ 181
  · exact press (l:=168) (U:=181) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu188 : i ≤ 188
  · exact press (l:=182) (U:=188) (K:=55) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu192 : i ≤ 192
  · exact press (l:=189) (U:=192) (K:=53) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=193) (U:=193) (K:=52) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell840_127 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 127 ≤ j) (hJ : j ≤ 129) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 51 ≤ k) (hK : k < 57) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨38,2,44,2,49,3⟩ 34 127 := by decide +kernel
  have hU : i ≤ 193 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 65 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu168 : i ≤ 168
  · exact press (l:=145) (U:=168) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu182 : i ≤ 182
  · exact press (l:=169) (U:=182) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu188 : i ≤ 188
  · exact press (l:=183) (U:=188) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu191 : i ≤ 191
  · exact press (l:=189) (U:=191) (K:=56) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=192) (U:=193) (K:=55) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell840_130 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 130 ≤ j) (hJ : j ≤ 133) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 51 ≤ k) (hK : k < 57) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨39,2,44,2,50,3⟩ 34 130 := by decide +kernel
  have hU : i ≤ 194 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 62 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu169 : i ≤ 169
  · exact press (l:=145) (U:=169) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu184 : i ≤ 184
  · exact press (l:=170) (U:=184) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu190 : i ≤ 190
  · exact press (l:=185) (U:=190) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu192 : i ≤ 192
  · exact press (l:=191) (U:=192) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu193 : i ≤ 193
  · exact press (l:=193) (U:=193) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=194) (U:=194) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell840_134 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 134 ≤ j) (hJ : j ≤ 137) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 51 ≤ k) (hK : k < 57) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨40,2,45,2,51,3⟩ 34 134 := by decide +kernel
  have hU : i ≤ 195 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 59 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu170 : i ≤ 170
  · exact press (l:=145) (U:=170) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu185 : i ≤ 185
  · exact press (l:=171) (U:=185) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu192 : i ≤ 192
  · exact press (l:=186) (U:=192) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu194 : i ≤ 194
  · exact press (l:=193) (U:=194) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=195) (U:=195) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell840_138 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 138 ≤ j) (hJ : j ≤ 142) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 51 ≤ k) (hK : k < 57) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨41,2,46,2,52,3⟩ 34 138 := by decide +kernel
  have hU : i ≤ 196 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 55 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu171 : i ≤ 171
  · exact press (l:=145) (U:=171) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu187 : i ≤ 187
  · exact press (l:=172) (U:=187) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu193 : i ≤ 193
  · exact press (l:=188) (U:=193) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu195 : i ≤ 195
  · exact press (l:=194) (U:=195) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=196) (U:=196) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell840_143 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 143 ≤ j) (hJ : j ≤ 148) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 51 ≤ k) (hK : k < 57) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨42,2,47,2,53,3⟩ 34 143 := by decide +kernel
  have hU : i ≤ 197 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 50 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu173 : i ≤ 173
  · exact press (l:=147) (U:=173) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu188 : i ≤ 188
  · exact press (l:=174) (U:=188) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu194 : i ≤ 194
  · exact press (l:=189) (U:=194) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=195) (U:=197) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell840_149 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 149 ≤ j) (hJ : j ≤ 155) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 51 ≤ k) (hK : k < 57) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨43,2,48,3,54,3⟩ 34 149 := by decide +kernel
  have hU : i ≤ 199 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 45 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu178 : i ≤ 178
  · exact press (l:=153) (U:=178) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu191 : i ≤ 191
  · exact press (l:=179) (U:=191) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu196 : i ≤ 196
  · exact press (l:=192) (U:=196) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu198 : i ≤ 198
  · exact press (l:=197) (U:=198) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=199) (U:=199) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell840_156 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 156 ≤ j) (hJ : j ≤ 165) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 51 ≤ k) (hK : k < 57) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨45,2,50,2,56,3⟩ 34 156 := by decide +kernel
  have hU : i ≤ 201 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 37 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu183 : i ≤ 183
  · exact press (l:=160) (U:=183) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu195 : i ≤ 195
  · exact press (l:=184) (U:=195) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu199 : i ≤ 199
  · exact press (l:=196) (U:=199) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=200) (U:=201) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell840_166 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 166 ≤ j) (hJ : j ≤ 176) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 51 ≤ k) (hK : k < 57) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨47,2,52,3,58,3⟩ 34 166 := by decide +kernel
  have hU : i ≤ 203 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 28 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu190 : i ≤ 190
  · exact press (l:=170) (U:=190) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu199 : i ≤ 199
  · exact press (l:=191) (U:=199) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  by_cases hu202 : i ≤ 202
  · exact press (l:=200) (U:=202) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=203) (U:=203) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

private theorem cell840_177 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s)
    (hS : s < 40) (hj : 177 ≤ j) (hJ : j ≤ 181) (_hd : j+4 ≤ i)
    (_h₀ : 145 ≤ i) (_hk : 51 ≤ k) (hK : k < 57) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have ht : Allowed ⟨49,3,55,2,61,3⟩ 34 177 := by decide +kernel
  have hU : i ≤ 204 := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hh := (early_price hp hr hS hn).1
    have h₁ : 24 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hJ 1)
    unfold spanGap at _hg
    omega
  by_cases hu198 : i ≤ 198
  · exact press (l:=181) (U:=198) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn
  exact press (l:=199) (U:=204) (K:=57) hp hr hs hS hj hJ ht
      (by decide +kernel) (by decide) (by omega) (by omega) (by omega) hK (by decide) hn

theorem spread840 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 34 ≤ s) (hS : s < 40)
    (hk : 51 ≤ k) (hK : k < 57) (hn : Necessary p false s i j k m L β ξ c y w) :
    840 ≤ spanGap i j := by
  by_contra! hg
  obtain ⟨hj,hJ,hd,_,hg',_,_⟩ := early_limits hp hr hS (by omega) hn
  have h₀ : 145 ≤ i := by unfold spanGap at hg'; omega
  have hj' : 107 ≤ j := by
    by_contra! h
    have he := (Rows60.exact_price hn.gate (by omega)).1
    have hl : j+1 ≤ 107 := by omega
    have hh := Nat.mul_le_mul hl hl
    omega
  by_cases h119 : j ≤ 119
  · exact cell840_107 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h126 : j ≤ 126
  · exact cell840_120 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h129 : j ≤ 129
  · exact cell840_127 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h133 : j ≤ 133
  · exact cell840_130 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h137 : j ≤ 137
  · exact cell840_134 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h142 : j ≤ 142
  · exact cell840_138 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h148 : j ≤ 148
  · exact cell840_143 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h155 : j ≤ 155
  · exact cell840_149 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h165 : j ≤ 165
  · exact cell840_156 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  by_cases h176 : j ≤ 176
  · exact cell840_166 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
  exact cell840_177 hp hr hs hS (by omega) (by omega) hd h₀ hk hK hg hn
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
private def bid53E_lower42_59 : Gain.Quote := {lower42_59 with k := 56}
private theorem bid53E_lower42_59_ok : Gain.Good bid53E_lower42_59 :=
  limit_quote lower42_59_ok (k:=56) (by decide)
private theorem band53E_31 :
    Gain.Rows34Harm.HarmBand bid53E_lower42_59 53 21375 24275 775 950 2824 := by decide +kernel
private theorem band53E_39 :
    Gain.Rows34Harm.HarmBand bid53E_lower42_59 53 21425 24275 975 1125 2654 := by decide +kernel
private theorem band53E_46 :
    Gain.Rows34Harm.HarmBand bid53E_lower42_59 53 21500 24275 1150 1275 2514 := by decide +kernel
private theorem band53E_52 :
    Gain.Rows34Harm.HarmBand bid53E_lower42_59 53 21550 24275 1300 1425 2402 := by decide +kernel
private theorem band53E_58 :
    Gain.Rows34Harm.HarmBand bid53E_lower42_59 53 21625 24275 1450 1550 2296 := by decide +kernel
private theorem band53E_63 :
    Gain.Rows34Harm.HarmBand bid53E_lower42_59 53 21675 24275 1575 1650 2212 := by decide +kernel
private theorem band53E_67 :
    Gain.Rows34Harm.HarmBand bid53E_lower42_59 53 21725 24275 1675 1725 2148 := by decide +kernel
private def bid53E_lower43_59 : Gain.Quote := {lower43_59 with k := 56}
private theorem bid53E_lower43_59_ok : Gain.Good bid53E_lower43_59 :=
  limit_quote lower43_59_ok (k:=56) (by decide)
private theorem band53E_70 :
    Gain.Rows34Harm.HarmBand bid53E_lower43_59 53 21775 24275 1750 1900 2102 := by decide +kernel
private theorem band53E_77 :
    Gain.Rows34Harm.HarmBand bid53E_lower43_59 53 21875 24275 1925 2025 1999 := by decide +kernel
private def bid53E_high980 : Gain.Quote := {high980 with k := 56}
private theorem bid53E_high980_ok : Gain.Good bid53E_high980 :=
  limit_quote high980_ok (k:=56) (by decide)
private theorem band53E_82 :
    Gain.Rows34Harm.HarmBand bid53E_high980 53 21950 24275 2050 2450 1930 := by decide +kernel
private theorem band53E_99 :
    Gain.Rows34Harm.HarmBand bid53E_high980 53 22225 24275 2475 2675 1720 := by decide +kernel
private def bid53E_high50 : Gain.Quote := {high50 with k := 56}
private theorem bid53E_high50_ok : Gain.Good bid53E_high50 :=
  limit_quote high50_ok (k:=56) (by decide)
private theorem band53E_108 :
    Gain.Rows60Rapid.Band bid53E_high50 53 22375 24275 2700 2925 1942 := by decide +kernel
private def bid53E_high600 : Gain.Quote := {high600 with k := 56}
private theorem bid53E_high600_ok : Gain.Good bid53E_high600 :=
  limit_quote high600_ok (k:=56) (by decide)
private theorem band53E_118 :
    Gain.Rows60Rapid.Band bid53E_high600 53 22550 24275 2950 3225 1841 := by decide +kernel

theorem range53E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 840 ≤ spanGap i j)
    (hk : 53 ≤ k) (hK : k ≤ 56) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 31 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=57) (J:=173) (Z:=31) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 129 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h38 : i-j ≤ 38
  · have hj' := Rows40.cornerSplitJ (d:=31) (t:=115) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid53E_lower42_59_ok band53E_31 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h45 : i-j ≤ 45
  · have hj' := Rows40.cornerSplitJ (d:=39) (t:=117) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid53E_lower42_59_ok band53E_39 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h51 : i-j ≤ 51
  · have hj' := Rows40.cornerSplitJ (d:=46) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid53E_lower42_59_ok band53E_46 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h57 : i-j ≤ 57
  · have hj' := Rows40.cornerSplitJ (d:=52) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid53E_lower42_59_ok band53E_52 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h62 : i-j ≤ 62
  · have hj' := Rows40.cornerSplitJ (d:=58) (t:=125) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid53E_lower42_59_ok band53E_58 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h66 : i-j ≤ 66
  · have hj' := Rows40.cornerSplitJ (d:=63) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid53E_lower42_59_ok band53E_63 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h69 : i-j ≤ 69
  · have hj' := Rows40.cornerSplitJ (d:=67) (t:=129) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid53E_lower42_59_ok band53E_67 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h76 : i-j ≤ 76
  · have hj' := Rows40.cornerSplitJ (d:=70) (t:=131) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid53E_lower43_59_ok band53E_70 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h81 : i-j ≤ 81
  · have hj' := Rows40.cornerSplitJ (d:=77) (t:=135) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid53E_lower43_59_ok band53E_77 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h98 : i-j ≤ 98
  · have hj' := Rows40.cornerSplitJ (d:=82) (t:=138) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid53E_high980_ok band53E_82 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h107 : i-j ≤ 107
  · have hj' := Rows40.cornerSplitJ (d:=99) (t:=149) hk (by omega) hj (by decide) hd.le hn
    have hg' : 960 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid53E_high980_ok band53E_99 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h117 : i-j ≤ 117
  · have hj' := Rows40.cornerSplitJ (d:=108) (t:=155) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid53E_high50_ok band53E_108 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := Rows40.cornerSplitJ (d:=118) (t:=162) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid53E_high600_ok band53E_118 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid52E_lower42_59 : Gain.Quote := {lower42_59 with k := 52}
private theorem bid52E_lower42_59_ok : Gain.Good bid52E_lower42_59 :=
  limit_quote lower42_59_ok (k:=52) (by decide)
private theorem band52E_35 :
    Gain.Rows34Harm.HarmBand bid52E_lower42_59 52 21375 24275 875 1100 2578 := by decide +kernel
private theorem band52E_45 :
    Gain.Rows34Harm.HarmBand bid52E_lower42_59 52 21450 24275 1125 1325 2376 := by decide +kernel
private theorem band52E_54 :
    Gain.Rows34Harm.HarmBand bid52E_lower42_59 52 21550 24275 1350 1525 2212 := by decide +kernel
private theorem band52E_62 :
    Gain.Rows34Harm.HarmBand bid52E_lower42_59 52 21625 24275 1550 1675 2077 := by decide +kernel
private theorem band52E_68 :
    Gain.Rows34Harm.HarmBand bid52E_lower42_59 52 21700 24275 1700 1775 1984 := by decide +kernel
private def bid52E_lower44_52 : Gain.Quote := {lower44_52 with k := 52}
private theorem bid52E_lower44_52_ok : Gain.Good bid52E_lower44_52 :=
  limit_quote lower44_52_ok (k:=52) (by decide)
private theorem band52E_72 :
    Gain.Rows34Harm.HarmBand bid52E_lower44_52 52 21775 24275 1800 2300 1925 := by decide +kernel
private def bid52E_high981 : Gain.Quote := {high981 with k := 52}
private theorem bid52E_high981_ok : Gain.Good bid52E_high981 :=
  limit_quote high981_ok (k:=52) (by decide)
private theorem band52E_93 :
    Gain.Rows34Harm.HarmBand bid52E_high981 52 22075 24275 2325 2725 1653 := by decide +kernel
private def bid52E_high50 : Gain.Quote := {high50 with k := 52}
private theorem bid52E_high50_ok : Gain.Good bid52E_high50 :=
  limit_quote high50_ok (k:=52) (by decide)
private theorem band52E_110 :
    Gain.Rows60Rapid.Band bid52E_high50 52 22375 24275 2750 2950 1813 := by decide +kernel
private def bid52E_high600 : Gain.Quote := {high600 with k := 52}
private theorem bid52E_high600_ok : Gain.Good bid52E_high600 :=
  limit_quote high600_ok (k:=52) (by decide)
private theorem band52E_119 :
    Gain.Rows60Rapid.Band bid52E_high600 52 22525 24275 2975 3275 1727 := by decide +kernel

theorem range52E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 840 ≤ spanGap i j)
    (hk : 52 ≤ k) (hK : k ≤ 52) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 35 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=53) (J:=168) (Z:=35) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 131 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h44 : i-j ≤ 44
  · have hj' := Rows40.cornerSplitJ (d:=35) (t:=115) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid52E_lower42_59_ok band52E_35 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h53 : i-j ≤ 53
  · have hj' := Rows40.cornerSplitJ (d:=45) (t:=118) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid52E_lower42_59_ok band52E_45 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h61 : i-j ≤ 61
  · have hj' := Rows40.cornerSplitJ (d:=54) (t:=122) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid52E_lower42_59_ok band52E_54 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h67 : i-j ≤ 67
  · have hj' := Rows40.cornerSplitJ (d:=62) (t:=125) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid52E_lower42_59_ok band52E_62 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h71 : i-j ≤ 71
  · have hj' := Rows40.cornerSplitJ (d:=68) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid52E_lower42_59_ok band52E_68 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h92 : i-j ≤ 92
  · have hj' := Rows40.cornerSplitJ (d:=72) (t:=131) hk (by omega) hj (by decide) hd.le hn
    have hg' : 880 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid52E_lower44_52_ok band52E_72 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h109 : i-j ≤ 109
  · have hj' := Rows40.cornerSplitJ (d:=93) (t:=143) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid52E_high981_ok band52E_93 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h118 : i-j ≤ 118
  · have hj' := Rows40.cornerSplitJ (d:=110) (t:=155) hk (by omega) hj (by decide) hd.le hn
    have hg' : 1100 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid52E_high50_ok band52E_110 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := Rows40.cornerSplitJ (d:=119) (t:=161) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid52E_high600_ok band52E_119 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid51E_lower42_59 : Gain.Quote := {lower42_59 with k := 51}
private theorem bid51E_lower42_59_ok : Gain.Good bid51E_lower42_59 :=
  limit_quote lower42_59_ok (k:=51) (by decide)
private theorem band51E_36 :
    Gain.Rows34Harm.HarmBand bid51E_lower42_59 51 21325 24275 900 1050 2515 := by decide +kernel
private theorem band51E_43 :
    Gain.Rows34Harm.HarmBand bid51E_lower42_59 51 21375 24275 1075 1200 2374 := by decide +kernel
private theorem band51E_49 :
    Gain.Rows34Harm.HarmBand bid51E_lower42_59 51 21450 24275 1225 1350 2261 := by decide +kernel
private theorem band51E_55 :
    Gain.Rows34Harm.HarmBand bid51E_lower42_59 51 21500 24275 1375 1475 2155 := by decide +kernel
private theorem band51E_60 :
    Gain.Rows34Harm.HarmBand bid51E_lower42_59 51 21575 24275 1500 1575 2071 := by decide +kernel
private theorem band51E_64 :
    Gain.Rows34Harm.HarmBand bid51E_lower42_59 51 21625 24275 1600 1650 2007 := by decide +kernel
private theorem band51E_67 :
    Gain.Rows34Harm.HarmBand bid51E_lower42_59 51 21650 24275 1675 1700 1961 := by decide +kernel
private theorem band51E_69 :
    Gain.Rows34Harm.HarmBand bid51E_lower42_59 51 21675 24275 1725 1725 1931 := by decide +kernel
private def bid51E_lower43_53 : Gain.Quote := {lower43_53 with k := 51}
private theorem bid51E_lower43_53_ok : Gain.Good bid51E_lower43_53 :=
  limit_quote lower43_53_ok (k:=51) (by decide)
private theorem band51E_70 :
    Gain.Rows34Harm.HarmBand bid51E_lower43_53 51 21700 24275 1750 2050 1916 := by decide +kernel
private def bid51E_lower45_51 : Gain.Quote := {lower45_51 with k := 51}
private theorem bid51E_lower45_51_ok : Gain.Good bid51E_lower45_51 :=
  limit_quote lower45_51_ok (k:=51) (by decide)
private theorem band51E_83 :
    Gain.Rows34Harm.HarmBand bid51E_lower45_51 51 21875 24275 2075 2550 1738 := by decide +kernel
private def bid51E_high981 : Gain.Quote := {high981 with k := 51}
private theorem bid51E_high981_ok : Gain.Good bid51E_high981 :=
  limit_quote high981_ok (k:=51) (by decide)
private theorem band51E_103 :
    Gain.Rows34Harm.HarmBand bid51E_high981 51 22225 24275 2575 2875 1509 := by decide +kernel
private def bid51E_high600 : Gain.Quote := {high600 with k := 51}
private theorem bid51E_high600_ok : Gain.Good bid51E_high600 :=
  limit_quote high600_ok (k:=51) (by decide)
private theorem band51E_116 :
    Gain.Rows60Rapid.Band bid51E_high600 51 22450 24275 2900 3300 1728 := by decide +kernel

theorem range51E (hp : p.σ=5) (hs : 34 ≤ s) (hS : s < 40)
    (hj : 101 ≤ j) (hJ : j ≤ 181) (hg : 840 ≤ spanGap i j)
    (hk : 51 ≤ k) (hK : k ≤ 51) (hd : j < i)
    (hc : 400*k+(i-j)*(i-j) < 38041)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hd₀ : 36 ≤ i-j := by
    by_contra! hx
    have hm := Rows40.cornerLower (K:=52) (J:=167) (Z:=36) hn.gate hd.le
      (by omega) (by omega) (by decide)
    unfold spanGap at hg
    omega
  have hU : i-j ≤ 132 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  by_cases h42 : i-j ≤ 42
  · have hj' := Rows40.cornerSplitJ (d:=36) (t:=113) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid51E_lower42_59_ok band51E_36 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h48 : i-j ≤ 48
  · have hj' := Rows40.cornerSplitJ (d:=43) (t:=115) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid51E_lower42_59_ok band51E_43 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h54 : i-j ≤ 54
  · have hj' := Rows40.cornerSplitJ (d:=49) (t:=118) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid51E_lower42_59_ok band51E_49 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h59 : i-j ≤ 59
  · have hj' := Rows40.cornerSplitJ (d:=55) (t:=120) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid51E_lower42_59_ok band51E_55 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h63 : i-j ≤ 63
  · have hj' := Rows40.cornerSplitJ (d:=60) (t:=123) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid51E_lower42_59_ok band51E_60 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h66 : i-j ≤ 66
  · have hj' := Rows40.cornerSplitJ (d:=64) (t:=125) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid51E_lower42_59_ok band51E_64 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h68 : i-j ≤ 68
  · have hj' := Rows40.cornerSplitJ (d:=67) (t:=126) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid51E_lower42_59_ok band51E_67 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h69 : i-j ≤ 69
  · have hj' := Rows40.cornerSplitJ (d:=69) (t:=127) hk (by omega) hj (by decide) hd.le hn
    have hg' : 840 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid51E_lower42_59_ok band51E_69 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h82 : i-j ≤ 82
  · have hj' := Rows40.cornerSplitJ (d:=70) (t:=128) hk (by omega) hj (by decide) hd.le hn
    have hg' : 860 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid51E_lower43_53_ok band51E_70 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h102 : i-j ≤ 102
  · have hj' := Rows40.cornerSplitJ (d:=83) (t:=135) hk (by omega) hj (by decide) hd.le hn
    have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid51E_lower45_51_ok band51E_83 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  by_cases h115 : i-j ≤ 115
  · have hj' := Rows40.cornerSplitJ (d:=103) (t:=149) hk (by omega) hj (by decide) hd.le hn
    have hg' : 980 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows34Harm.reject hp bid51E_high981_ok band51E_103 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK hn
  have hj' := Rows40.cornerSplitJ (d:=116) (t:=158) hk (by omega) hj (by decide) hd.le hn
  have hg' : 1200 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid51E_high600_ok band51E_116 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) (by unfold Gain.Rows60Rapid.radius; omega)
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn

theorem below51 : Below 34 51 := by
  intro p s i j k m L β ξ c y w hp hr hs hS hn
  by_contra! hk
  have hu := below57 hp hr hs hS hn
  obtain ⟨hj,hJ,hd',_⟩ := early_limits hp hr hS (by omega) hn
  have hd : j < i := by omega
  have hc := (early_price hp hr hS hn).1
  have hg := spread840 hp hr hs hS hk hu hn
  by_cases h53 : 53 ≤ k
  · exact range53E hp hs hS hj hJ hg h53 (by omega) hd hc hn
  by_cases h52 : 52 ≤ k
  · exact range52E hp hs hS hj hJ hg h52 (by omega) hd hc hn
  exact range51E hp hs hS hj hJ hg hk (by omega) hd hc hn

theorem actual51 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (18.5:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.51 := by
  have ha' : a ∈ Icc (centerLo 34) 28.75 := by
    rw [show centerLo 34 = (18.5:ℝ) by norm_num [centerLo]]
    exact ha
  have he := lift_real (by decide : 8 ≤ (34:ℕ)) (by decide : 27 ≤ (51:ℕ))
    below51 ht hp hk hi ha' ho hq hu hc
  norm_num at he ⊢
  exact he

end Wits.Gaussian.V14.Geo.OuterTrial.Rows34
