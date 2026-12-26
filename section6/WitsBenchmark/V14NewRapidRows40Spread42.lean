/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows40Gap
public import WitsBenchmark.V14CP51Cap
public import WitsBenchmark.V14NewRapidRows40Front_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows40
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open FineGate.Force FineGate.Force.Curved.Rows60Fine
set_option maxHeartbeats 45000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem press42 {z l u h A : ℕ}
    (hw : β=(6:ℝ)/40) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hx : A=45 ∨ 8800+(h+1)*(h+1) ≤ 400*A+(l-h)*(l-h)) (hr : A ≤ FineGate.Force.Curved.Rows60Fine.budget z l u 6 h)
    (hK : k < 45) (hd : j ≤ i) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he := (Rows60.exact_price hn.gate hd).1
  have h₁ : l-h ≤ i-j := by omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have hk : k < A := by omega
  exact FineGate.Force.Curved.Rows60Fine.discard hl hi hu hw hm hz hj hr hk (fromCell hn)

private theorem lower42_101 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 101 ≤ j) (hJ : j ≤ 114) (hd : j < i) (_ht : 42 ≤ k)
    (hK : k < 45) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=35) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 186 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 73 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h135 : i ≤ 135
  · exact press42 (l:=111) (u:=135) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h164 : i ≤ 164
  · exact press42 (l:=136) (u:=164) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h184 : i ≤ 184
  · exact press42 (l:=165) (u:=184) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press42 (l:=185) (u:=186) (A:=43) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower42_115 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 115 ≤ j) (hJ : j ≤ 119) (hd : j < i) (_ht : 42 ≤ k)
    (hK : k < 45) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=39) (n:=1) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 198 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 80 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h147 : i ≤ 147
  · exact press42 (l:=116) (u:=147) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h177 : i ≤ 177
  · exact press42 (l:=148) (u:=177) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h193 : i ≤ 193
  · exact press42 (l:=178) (u:=193) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press42 (l:=194) (u:=198) (A:=44) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower42_120 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 120 ≤ j) (hJ : j ≤ 121) (hd : j < i) (_ht : 42 ≤ k)
    (hK : k < 45) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=40) (n:=1) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 203 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 83 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h154 : i ≤ 154
  · exact press42 (l:=121) (u:=154) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h183 : i ≤ 183
  · exact press42 (l:=155) (u:=183) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h196 : i ≤ 196
  · exact press42 (l:=184) (u:=196) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h201 : i ≤ 201
  · exact press42 (l:=197) (u:=201) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press42 (l:=202) (u:=203) (A:=43) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower42_122 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 122 ≤ j) (hJ : j ≤ 125) (hd : j < i) (_ht : 42 ≤ k)
    (hK : k < 45) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=40) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 205 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 81 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h158 : i ≤ 158
  · exact press42 (l:=123) (u:=158) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h186 : i ≤ 186
  · exact press42 (l:=159) (u:=186) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h199 : i ≤ 199
  · exact press42 (l:=187) (u:=199) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h203 : i ≤ 203
  · exact press42 (l:=200) (u:=203) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h204 : i ≤ 204
  · exact press42 (l:=204) (u:=204) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press42 (l:=205) (u:=205) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower42_126 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 126 ≤ j) (hJ : j ≤ 132) (hd : j < i) (_ht : 42 ≤ k)
    (hK : k < 45) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=41) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 206 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 75 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h162 : i ≤ 162
  · exact press42 (l:=127) (u:=162) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h189 : i ≤ 189
  · exact press42 (l:=163) (u:=189) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h200 : i ≤ 200
  · exact press42 (l:=190) (u:=200) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h204 : i ≤ 204
  · exact press42 (l:=201) (u:=204) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h205 : i ≤ 205
  · exact press42 (l:=205) (u:=205) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press42 (l:=206) (u:=206) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower42_133 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 133 ≤ j) (hJ : j ≤ 141) (hd : j < i) (_ht : 42 ≤ k)
    (hK : k < 45) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=43) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 208 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 68 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h171 : i ≤ 171
  · exact press42 (l:=134) (u:=171) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h195 : i ≤ 195
  · exact press42 (l:=172) (u:=195) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h204 : i ≤ 204
  · exact press42 (l:=196) (u:=204) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h207 : i ≤ 207
  · exact press42 (l:=205) (u:=207) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press42 (l:=208) (u:=208) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower42_142 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 142 ≤ j) (hJ : j ≤ 151) (hd : j < i) (_ht : 42 ≤ k)
    (hK : k < 45) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=45) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 210 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 60 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h180 : i ≤ 180
  · exact press42 (l:=143) (u:=180) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h200 : i ≤ 200
  · exact press42 (l:=181) (u:=200) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h208 : i ≤ 208
  · exact press42 (l:=201) (u:=208) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press42 (l:=209) (u:=210) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower42_152 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 152 ≤ j) (hJ : j ≤ 164) (hd : j < i) (_ht : 42 ≤ k)
    (hK : k < 45) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=47) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 212 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 49 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h188 : i ≤ 188
  · exact press42 (l:=153) (u:=188) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h205 : i ≤ 205
  · exact press42 (l:=189) (u:=205) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h211 : i ≤ 211
  · exact press42 (l:=206) (u:=211) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press42 (l:=212) (u:=212) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower42_165 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 165 ≤ j) (hJ : j ≤ 179) (hd : j < i) (_ht : 42 ≤ k)
    (hK : k < 45) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=50) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 215 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 37 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h197 : i ≤ 197
  · exact press42 (l:=166) (u:=197) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h210 : i ≤ 210
  · exact press42 (l:=198) (u:=210) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press42 (l:=211) (u:=215) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower42_180 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 180 ≤ j) (hJ : j ≤ 189) (hd : j < i) (_ht : 42 ≤ k)
    (hK : k < 45) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=54) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 217 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 29 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h208 : i ≤ 208
  · exact press42 (l:=181) (u:=208) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press42 (l:=209) (u:=217) (A:=45) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

theorem spread42 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hk : 42 ≤ k) (hK : k < 45)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    101 ≤ j ∧ 900 ≤ spanGap i j := by
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hj := front hp hr (by omega) hS hn
  refine ⟨hj,?_⟩
  by_contra! hg
  by_cases h114 : j ≤ 114
  · exact lower42_101 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h119 : j ≤ 119
  · exact lower42_115 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h121 : j ≤ 121
  · exact lower42_120 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h125 : j ≤ 125
  · exact lower42_122 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h132 : j ≤ 132
  · exact lower42_126 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h141 : j ≤ 141
  · exact lower42_133 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h151 : j ≤ 151
  · exact lower42_142 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h164 : j ≤ 164
  · exact lower42_152 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h179 : j ≤ 179
  · exact lower42_165 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  exact lower42_180 hp hr hs hS (by omega) (by omega) hd hk hK hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
