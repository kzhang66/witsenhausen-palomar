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

private theorem press32 {z l u h A : ℕ}
    (hw : β=(6:ℝ)/40) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hx : A=36 ∨ 8800+(h+1)*(h+1) ≤ 400*A+(l-h)*(l-h)) (hr : A ≤ FineGate.Force.Curved.Rows60Fine.budget z l u 6 h)
    (hK : k < 36) (hd : j ≤ i) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he := (Rows60.exact_price hn.gate hd).1
  have h₁ : l-h ≤ i-j := by omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have hk : k < A := by omega
  exact FineGate.Force.Curved.Rows60Fine.discard hl hi hu hw hm hz hj hr hk (fromCell hn)

private theorem lower32_101 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 101 ≤ j) (hJ : j ≤ 110) (hd : j < i) (_ht : 32 ≤ k)
    (hK : k < 36) (_hg : spanGap i j < 940)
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
  have hU : i ≤ 201 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 92 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h142 : i ≤ 142
  · exact press32 (l:=111) (u:=142) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h177 : i ≤ 177
  · exact press32 (l:=143) (u:=177) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h196 : i ≤ 196
  · exact press32 (l:=178) (u:=196) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press32 (l:=197) (u:=201) (A:=34) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower32_111 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 111 ≤ j) (hJ : j ≤ 114) (hd : j < i) (_ht : 32 ≤ k)
    (hK : k < 36) (_hg : spanGap i j < 940)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=38) (n:=1) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 210 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 97 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h146 : i ≤ 146
  · exact press32 (l:=112) (u:=146) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h182 : i ≤ 182
  · exact press32 (l:=147) (u:=182) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h200 : i ≤ 200
  · exact press32 (l:=183) (u:=200) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h206 : i ≤ 206
  · exact press32 (l:=201) (u:=206) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press32 (l:=207) (u:=210) (A:=34) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower32_115 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 115 ≤ j) (hJ : j ≤ 116) (hd : j < i) (_ht : 32 ≤ k)
    (hK : k < 36) (_hg : spanGap i j < 940)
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
  have hU : i ≤ 211 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 96 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h153 : i ≤ 153
  · exact press32 (l:=116) (u:=153) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h188 : i ≤ 188
  · exact press32 (l:=154) (u:=188) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h204 : i ≤ 204
  · exact press32 (l:=189) (u:=204) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h209 : i ≤ 209
  · exact press32 (l:=205) (u:=209) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press32 (l:=210) (u:=211) (A:=35) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower32_117 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 117 ≤ j) (hJ : j ≤ 122) (hd : j < i) (_ht : 32 ≤ k)
    (hK : k < 36) (_hg : spanGap i j < 940)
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
  have hU : i ≤ 212 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 91 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h156 : i ≤ 156
  · exact press32 (l:=118) (u:=156) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h190 : i ≤ 190
  · exact press32 (l:=157) (u:=190) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h205 : i ≤ 205
  · exact press32 (l:=191) (u:=205) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h210 : i ≤ 210
  · exact press32 (l:=206) (u:=210) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h211 : i ≤ 211
  · exact press32 (l:=211) (u:=211) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press32 (l:=212) (u:=212) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower32_123 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 123 ≤ j) (hJ : j ≤ 127) (hd : j < i) (_ht : 32 ≤ k)
    (hK : k < 36) (_hg : spanGap i j < 940)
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
  have hU : i ≤ 213 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 87 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h164 : i ≤ 164
  · exact press32 (l:=124) (u:=164) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h195 : i ≤ 195
  · exact press32 (l:=165) (u:=195) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h208 : i ≤ 208
  · exact press32 (l:=196) (u:=208) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h212 : i ≤ 212
  · exact press32 (l:=209) (u:=212) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press32 (l:=213) (u:=213) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower32_128 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 128 ≤ j) (hJ : j ≤ 132) (hd : j < i) (_ht : 32 ≤ k)
    (hK : k < 36) (_hg : spanGap i j < 940)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=42) (n:=1) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 214 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 83 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h170 : i ≤ 170
  · exact press32 (l:=129) (u:=170) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h199 : i ≤ 199
  · exact press32 (l:=171) (u:=199) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h210 : i ≤ 210
  · exact press32 (l:=200) (u:=210) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h213 : i ≤ 213
  · exact press32 (l:=211) (u:=213) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press32 (l:=214) (u:=214) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower32_133 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 133 ≤ j) (hJ : j ≤ 141) (hd : j < i) (_ht : 32 ≤ k)
    (hK : k < 36) (_hg : spanGap i j < 940)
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
  have hU : i ≤ 216 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 76 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h177 : i ≤ 177
  · exact press32 (l:=134) (u:=177) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h204 : i ≤ 204
  · exact press32 (l:=178) (u:=204) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h213 : i ≤ 213
  · exact press32 (l:=205) (u:=213) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press32 (l:=214) (u:=216) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower32_142 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 142 ≤ j) (hJ : j ≤ 154) (hd : j < i) (_ht : 32 ≤ k)
    (hK : k < 36) (_hg : spanGap i j < 940)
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
  have hU : i ≤ 218 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 65 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h186 : i ≤ 186
  · exact press32 (l:=143) (u:=186) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h209 : i ≤ 209
  · exact press32 (l:=187) (u:=209) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h216 : i ≤ 216
  · exact press32 (l:=210) (u:=216) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press32 (l:=217) (u:=218) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower32_155 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 155 ≤ j) (hJ : j ≤ 169) (hd : j < i) (_ht : 32 ≤ k)
    (hK : k < 36) (_hg : spanGap i j < 940)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=48) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 221 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 53 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h196 : i ≤ 196
  · exact press32 (l:=156) (u:=196) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h215 : i ≤ 215
  · exact press32 (l:=197) (u:=215) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h220 : i ≤ 220
  · exact press32 (l:=216) (u:=220) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press32 (l:=221) (u:=221) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower32_170 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 170 ≤ j) (hJ : j ≤ 189) (hd : j < i) (_ht : 32 ≤ k)
    (hK : k < 36) (_hg : spanGap i j < 940)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=52) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 225 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 37 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h207 : i ≤ 207
  · exact press32 (l:=171) (u:=207) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h221 : i ≤ 221
  · exact press32 (l:=208) (u:=221) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press32 (l:=222) (u:=225) (A:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

theorem spread32 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hk : 32 ≤ k) (hK : k < 36)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    101 ≤ j ∧ 940 ≤ spanGap i j := by
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hj := front hp hr (by omega) hS hn
  refine ⟨hj,?_⟩
  by_contra! hg
  by_cases h110 : j ≤ 110
  · exact lower32_101 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h114 : j ≤ 114
  · exact lower32_111 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h116 : j ≤ 116
  · exact lower32_115 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h122 : j ≤ 122
  · exact lower32_117 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h127 : j ≤ 127
  · exact lower32_123 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h132 : j ≤ 132
  · exact lower32_128 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h141 : j ≤ 141
  · exact lower32_133 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h154 : j ≤ 154
  · exact lower32_142 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h169 : j ≤ 169
  · exact lower32_155 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  exact lower32_170 hp hr hs hS (by omega) (by omega) hd hk hK hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
