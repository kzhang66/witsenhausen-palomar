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

private theorem press36 {z l u h A : ℕ}
    (hw : β=(6:ℝ)/40) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hx : A=41 ∨ 8800+(h+1)*(h+1) ≤ 400*A+(l-h)*(l-h)) (hr : A ≤ FineGate.Force.Curved.Rows60Fine.budget z l u 6 h)
    (hK : k < 41) (hd : j ≤ i) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he := (Rows60.exact_price hn.gate hd).1
  have h₁ : l-h ≤ i-j := by omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have hk : k < A := by omega
  exact FineGate.Force.Curved.Rows60Fine.discard hl hi hu hw hm hz hj hr hk (fromCell hn)

private theorem lower36_101 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 101 ≤ j) (hJ : j ≤ 111) (hd : j < i) (_ht : 36 ≤ k)
    (hK : k < 41) (_hg : spanGap i j < 920)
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
  have hU : i ≤ 194 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 84 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h139 : i ≤ 139
  · exact press36 (l:=111) (u:=139) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h171 : i ≤ 171
  · exact press36 (l:=140) (u:=171) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h190 : i ≤ 190
  · exact press36 (l:=172) (u:=190) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press36 (l:=191) (u:=194) (A:=38) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower36_112 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 112 ≤ j) (hJ : j ≤ 117) (hd : j < i) (_ht : 36 ≤ k)
    (hK : k < 41) (_hg : spanGap i j < 920)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=38) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 207 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 91 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h146 : i ≤ 146
  · exact press36 (l:=113) (u:=146) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h179 : i ≤ 179
  · exact press36 (l:=147) (u:=179) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h197 : i ≤ 197
  · exact press36 (l:=180) (u:=197) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h203 : i ≤ 203
  · exact press36 (l:=198) (u:=203) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press36 (l:=204) (u:=207) (A:=38) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower36_118 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 118 ≤ j) (hJ : j ≤ 119) (hd : j < i) (_ht : 36 ≤ k)
    (hK : k < 41) (_hg : spanGap i j < 920)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=39) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 207 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 89 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h155 : i ≤ 155
  · exact press36 (l:=119) (u:=155) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h186 : i ≤ 186
  · exact press36 (l:=156) (u:=186) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h200 : i ≤ 200
  · exact press36 (l:=187) (u:=200) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h205 : i ≤ 205
  · exact press36 (l:=201) (u:=205) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press36 (l:=206) (u:=207) (A:=40) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower36_120 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 120 ≤ j) (hJ : j ≤ 120) (hd : j < i) (_ht : 36 ≤ k)
    (hK : k < 41) (_hg : spanGap i j < 920)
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
  have hU : i ≤ 208 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 89 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h157 : i ≤ 157
  · exact press36 (l:=121) (u:=157) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h187 : i ≤ 187
  · exact press36 (l:=158) (u:=187) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h201 : i ≤ 201
  · exact press36 (l:=188) (u:=201) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h205 : i ≤ 205
  · exact press36 (l:=202) (u:=205) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h207 : i ≤ 207
  · exact press36 (l:=206) (u:=207) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press36 (l:=208) (u:=208) (A:=40) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower36_121 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 121 ≤ j) (hJ : j ≤ 123) (hd : j < i) (_ht : 36 ≤ k)
    (hK : k < 41) (_hg : spanGap i j < 920)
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
  have hU : i ≤ 208 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 86 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h159 : i ≤ 159
  · exact press36 (l:=122) (u:=159) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h189 : i ≤ 189
  · exact press36 (l:=160) (u:=189) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h202 : i ≤ 202
  · exact press36 (l:=190) (u:=202) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h207 : i ≤ 207
  · exact press36 (l:=203) (u:=207) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press36 (l:=208) (u:=208) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower36_124 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 124 ≤ j) (hJ : j ≤ 124) (hd : j < i) (_ht : 36 ≤ k)
    (hK : k < 41) (_hg : spanGap i j < 920)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=41) (n:=1) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 208 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 85 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h162 : i ≤ 162
  · exact press36 (l:=125) (u:=162) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h191 : i ≤ 191
  · exact press36 (l:=163) (u:=191) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h203 : i ≤ 203
  · exact press36 (l:=192) (u:=203) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h207 : i ≤ 207
  · exact press36 (l:=204) (u:=207) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press36 (l:=208) (u:=208) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower36_125 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 125 ≤ j) (hJ : j ≤ 128) (hd : j < i) (_ht : 36 ≤ k)
    (hK : k < 41) (_hg : spanGap i j < 920)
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
  have hU : i ≤ 209 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 82 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h164 : i ≤ 164
  · exact press36 (l:=126) (u:=164) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h193 : i ≤ 193
  · exact press36 (l:=165) (u:=193) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h205 : i ≤ 205
  · exact press36 (l:=194) (u:=205) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h208 : i ≤ 208
  · exact press36 (l:=206) (u:=208) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press36 (l:=209) (u:=209) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower36_129 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 129 ≤ j) (hJ : j ≤ 135) (hd : j < i) (_ht : 36 ≤ k)
    (hK : k < 41) (_hg : spanGap i j < 920)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=42) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 211 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 77 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h169 : i ≤ 169
  · exact press36 (l:=130) (u:=169) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h196 : i ≤ 196
  · exact press36 (l:=170) (u:=196) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h206 : i ≤ 206
  · exact press36 (l:=197) (u:=206) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h210 : i ≤ 210
  · exact press36 (l:=207) (u:=210) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press36 (l:=211) (u:=211) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower36_136 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 136 ≤ j) (hJ : j ≤ 142) (hd : j < i) (_ht : 36 ≤ k)
    (hK : k < 41) (_hg : spanGap i j < 920)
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
  have hU : i ≤ 212 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 71 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h176 : i ≤ 176
  · exact press36 (l:=137) (u:=176) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h200 : i ≤ 200
  · exact press36 (l:=177) (u:=200) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h208 : i ≤ 208
  · exact press36 (l:=201) (u:=208) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h211 : i ≤ 211
  · exact press36 (l:=209) (u:=211) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press36 (l:=212) (u:=212) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower36_143 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 143 ≤ j) (hJ : j ≤ 151) (hd : j < i) (_ht : 36 ≤ k)
    (hK : k < 41) (_hg : spanGap i j < 920)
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
  have hU : i ≤ 214 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 64 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h183 : i ≤ 183
  · exact press36 (l:=144) (u:=183) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h204 : i ≤ 204
  · exact press36 (l:=184) (u:=204) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h211 : i ≤ 211
  · exact press36 (l:=205) (u:=211) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press36 (l:=212) (u:=214) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower36_152 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 152 ≤ j) (hJ : j ≤ 161) (hd : j < i) (_ht : 36 ≤ k)
    (hK : k < 41) (_hg : spanGap i j < 920)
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
  have hU : i ≤ 216 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 56 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h191 : i ≤ 191
  · exact press36 (l:=153) (u:=191) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h209 : i ≤ 209
  · exact press36 (l:=192) (u:=209) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h215 : i ≤ 215
  · exact press36 (l:=210) (u:=215) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press36 (l:=216) (u:=216) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower36_162 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 162 ≤ j) (hJ : j ≤ 178) (hd : j < i) (_ht : 36 ≤ k)
    (hK : k < 41) (_hg : spanGap i j < 920)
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
  have hU : i ≤ 219 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 42 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h198 : i ≤ 198
  · exact press36 (l:=163) (u:=198) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h213 : i ≤ 213
  · exact press36 (l:=199) (u:=213) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h218 : i ≤ 218
  · exact press36 (l:=214) (u:=218) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press36 (l:=219) (u:=219) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower36_179 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 179 ≤ j) (hJ : j ≤ 189) (hd : j < i) (_ht : 36 ≤ k)
    (hK : k < 41) (_hg : spanGap i j < 920)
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
  have hU : i ≤ 221 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 33 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h210 : i ≤ 210
  · exact press36 (l:=180) (u:=210) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press36 (l:=211) (u:=221) (A:=41) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

theorem spread36 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hk : 36 ≤ k) (hK : k < 41)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    101 ≤ j ∧ 920 ≤ spanGap i j := by
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hj := front hp hr (by omega) hS hn
  refine ⟨hj,?_⟩
  by_contra! hg
  by_cases h111 : j ≤ 111
  · exact lower36_101 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h117 : j ≤ 117
  · exact lower36_112 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h119 : j ≤ 119
  · exact lower36_118 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h120 : j ≤ 120
  · exact lower36_120 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h123 : j ≤ 123
  · exact lower36_121 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h124 : j ≤ 124
  · exact lower36_124 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h128 : j ≤ 128
  · exact lower36_125 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h135 : j ≤ 135
  · exact lower36_129 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h142 : j ≤ 142
  · exact lower36_136 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h151 : j ≤ 151
  · exact lower36_143 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h161 : j ≤ 161
  · exact lower36_152 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h178 : j ≤ 178
  · exact lower36_162 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  exact lower36_179 hp hr hs hS (by omega) (by omega) hd hk hK hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
