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

private theorem press45H {z l u h A : ℕ}
    (hw : β=(6:ℝ)/40) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hx : A=50 ∨ 8800+(h+1)*(h+1) ≤ 400*A+(l-h)*(l-h)) (hr : A ≤ FineGate.Force.Curved.Rows60Fine.budget z l u 6 h)
    (hK : k < 50) (hd : j ≤ i) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he := (Rows60.exact_price hn.gate hd).1
  have h₁ : l-h ≤ i-j := by omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have hk : k < A := by omega
  exact FineGate.Force.Curved.Rows60Fine.discard hl hi hu hw hm hz hj hr hk (fromCell hn)

private theorem lower45H_101 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 44 ≤ s)
    (hS : s < 60) (hj : 101 ≤ j) (hJ : j ≤ 116) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=37) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 182 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 67 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr (by omega) hS hn
    unfold spanGap at _hg
    omega
  by_cases h134 : i ≤ 134
  · exact press45H (l:=111) (u:=134) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h163 : i ≤ 163
  · exact press45H (l:=135) (u:=163) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press45H (l:=164) (u:=182) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower45H_117 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 44 ≤ s)
    (hS : s < 60) (hj : 117 ≤ j) (hJ : j ≤ 123) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 900)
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
  have hU : i ≤ 201 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 79 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr (by omega) hS hn
    unfold spanGap at _hg
    omega
  by_cases h150 : i ≤ 150
  · exact press45H (l:=118) (u:=150) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h180 : i ≤ 180
  · exact press45H (l:=151) (u:=180) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h195 : i ≤ 195
  · exact press45H (l:=181) (u:=195) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press45H (l:=196) (u:=201) (A:=48) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower45H_124 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 44 ≤ s)
    (hS : s < 60) (hj : 124 ≤ j) (hJ : j ≤ 126) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=43) (n:=1) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 205 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 80 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr (by omega) hS hn
    unfold spanGap at _hg
    omega
  by_cases h159 : i ≤ 159
  · exact press45H (l:=125) (u:=159) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h186 : i ≤ 186
  · exact press45H (l:=160) (u:=186) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h198 : i ≤ 198
  · exact press45H (l:=187) (u:=198) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h203 : i ≤ 203
  · exact press45H (l:=199) (u:=203) (A:=49) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press45H (l:=204) (u:=205) (A:=48) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower45H_127 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 44 ≤ s)
    (hS : s < 60) (hj : 127 ≤ j) (hJ : j ≤ 128) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 900)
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
  have hU : i ≤ 205 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 78 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr (by omega) hS hn
    unfold spanGap at _hg
    omega
  by_cases h164 : i ≤ 164
  · exact press45H (l:=128) (u:=164) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h190 : i ≤ 190
  · exact press45H (l:=165) (u:=190) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h200 : i ≤ 200
  · exact press45H (l:=191) (u:=200) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h204 : i ≤ 204
  · exact press45H (l:=201) (u:=204) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press45H (l:=205) (u:=205) (A:=49) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower45H_129 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 44 ≤ s)
    (hS : s < 60) (hj : 129 ≤ j) (hJ : j ≤ 132) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=44) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 206 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 75 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr (by omega) hS hn
    unfold spanGap at _hg
    omega
  by_cases h166 : i ≤ 166
  · exact press45H (l:=130) (u:=166) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h192 : i ≤ 192
  · exact press45H (l:=167) (u:=192) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h202 : i ≤ 202
  · exact press45H (l:=193) (u:=202) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h205 : i ≤ 205
  · exact press45H (l:=203) (u:=205) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press45H (l:=206) (u:=206) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower45H_133 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 44 ≤ s)
    (hS : s < 60) (hj : 133 ≤ j) (hJ : j ≤ 139) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 900)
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
  have hU : i ≤ 207 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 69 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr (by omega) hS hn
    unfold spanGap at _hg
    omega
  by_cases h171 : i ≤ 171
  · exact press45H (l:=134) (u:=171) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h195 : i ≤ 195
  · exact press45H (l:=172) (u:=195) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h204 : i ≤ 204
  · exact press45H (l:=196) (u:=204) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press45H (l:=205) (u:=207) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower45H_140 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 44 ≤ s)
    (hS : s < 60) (hj : 140 ≤ j) (hJ : j ≤ 146) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=47) (n:=1) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 209 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 64 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr (by omega) hS hn
    unfold spanGap at _hg
    omega
  by_cases h177 : i ≤ 177
  · exact press45H (l:=141) (u:=177) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h198 : i ≤ 198
  · exact press45H (l:=178) (u:=198) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h206 : i ≤ 206
  · exact press45H (l:=199) (u:=206) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h208 : i ≤ 208
  · exact press45H (l:=207) (u:=208) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press45H (l:=209) (u:=209) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower45H_147 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 44 ≤ s)
    (hS : s < 60) (hj : 147 ≤ j) (hJ : j ≤ 156) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 900)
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
  have hU : i ≤ 211 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 56 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr (by omega) hS hn
    unfold spanGap at _hg
    omega
  by_cases h183 : i ≤ 183
  · exact press45H (l:=148) (u:=183) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h202 : i ≤ 202
  · exact press45H (l:=184) (u:=202) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h208 : i ≤ 208
  · exact press45H (l:=203) (u:=208) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h210 : i ≤ 210
  · exact press45H (l:=209) (u:=210) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press45H (l:=211) (u:=211) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower45H_157 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 44 ≤ s)
    (hS : s < 60) (hj : 157 ≤ j) (hJ : j ≤ 169) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  have h₀ : 111 ≤ i := by
    by_contra! h
    have ht := Rows60.first_ten (by omega) hn
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hj₀ := Nat.mul_le_mul (show j+1 ≤ 110 by omega) (show j+1 ≤ 110 by omega)
    omega
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=51) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 213 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 45 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr (by omega) hS hn
    unfold spanGap at _hg
    omega
  by_cases h192 : i ≤ 192
  · exact press45H (l:=158) (u:=192) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h208 : i ≤ 208
  · exact press45H (l:=193) (u:=208) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press45H (l:=209) (u:=213) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower45H_170 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 44 ≤ s)
    (hS : s < 60) (hj : 170 ≤ j) (hJ : j ≤ 189) (hd : j < i) (_ht : 45 ≤ k)
    (hK : k < 50) (_hg : spanGap i j < 900)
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
    have hh := cap hp hr (by omega) hS hn
    unfold spanGap at _hg
    omega
  by_cases h200 : i ≤ 200
  · exact press45H (l:=171) (u:=200) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h212 : i ≤ 212
  · exact press45H (l:=201) (u:=212) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h216 : i ≤ 216
  · exact press45H (l:=213) (u:=216) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press45H (l:=217) (u:=217) (A:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

theorem spread45H (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 44 ≤ s)
    (hS : s < 60) (hk : 45 ≤ k) (hK : k < 50)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    101 ≤ j ∧ 900 ≤ spanGap i j := by
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hj := front hp hr (by omega) hS hn
  refine ⟨hj,?_⟩
  by_contra! hg
  by_cases h116 : j ≤ 116
  · exact lower45H_101 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h123 : j ≤ 123
  · exact lower45H_117 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h126 : j ≤ 126
  · exact lower45H_124 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h128 : j ≤ 128
  · exact lower45H_127 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h132 : j ≤ 132
  · exact lower45H_129 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h139 : j ≤ 139
  · exact lower45H_133 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h146 : j ≤ 146
  · exact lower45H_140 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h156 : j ≤ 156
  · exact lower45H_147 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h169 : j ≤ 169
  · exact lower45H_157 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  exact lower45H_170 hp hr hs hS (by omega) (by omega) hd hk hK hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
