/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows40Gap
public import WitsBenchmark.V14CP51Cap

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

private theorem press56 {z l u h A : ℕ}
    (hw : β=(6:ℝ)/40) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hx : A=60 ∨ 8800+(h+1)*(h+1) ≤ 400*A+(l-h)*(l-h)) (hr : A ≤ FineGate.Force.Curved.Rows60Fine.budget z l u 6 h)
    (hK : k < 60) (hd : j ≤ i) (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he := (Rows60.exact_price hn.gate hd).1
  have h₁ : l-h ≤ i-j := by omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have hk : k < A := by omega
  exact FineGate.Force.Curved.Rows60Fine.discard hl hi hu hw hm hz hj hr hk (fromCell hn)

private theorem lower56_116 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 116 ≤ j) (hJ : j ≤ 126) (hd : j < i) (_ht : 56 ≤ k)
    (hK : k < 60) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=39) (n:=1) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 176 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 51 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h137 : i ≤ 137
  · exact press56 (l:=117) (u:=137) (A:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h161 : i ≤ 161
  · exact press56 (l:=138) (u:=161) (A:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press56 (l:=162) (u:=176) (A:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower56_127 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 127 ≤ j) (hJ : j ≤ 132) (hd : j < i) (_ht : 56 ≤ k)
    (hK : k < 60) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=41) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 194 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 63 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h155 : i ≤ 155
  · exact press56 (l:=128) (u:=155) (A:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h177 : i ≤ 177
  · exact press56 (l:=156) (u:=177) (A:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h188 : i ≤ 188
  · exact press56 (l:=178) (u:=188) (A:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h192 : i ≤ 192
  · exact press56 (l:=189) (u:=192) (A:=59) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press56 (l:=193) (u:=194) (A:=57) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower56_133 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 133 ≤ j) (hJ : j ≤ 141) (hd : j < i) (_ht : 56 ≤ k)
    (hK : k < 60) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=43) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 196 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 56 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h162 : i ≤ 162
  · exact press56 (l:=134) (u:=162) (A:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h182 : i ≤ 182
  · exact press56 (l:=163) (u:=182) (A:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h191 : i ≤ 191
  · exact press56 (l:=183) (u:=191) (A:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h195 : i ≤ 195
  · exact press56 (l:=192) (u:=195) (A:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press56 (l:=196) (u:=196) (A:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower56_142 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 142 ≤ j) (hJ : j ≤ 153) (hd : j < i) (_ht : 56 ≤ k)
    (hK : k < 60) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=45) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 198 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 46 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h171 : i ≤ 171
  · exact press56 (l:=143) (u:=171) (A:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h188 : i ≤ 188
  · exact press56 (l:=172) (u:=188) (A:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h195 : i ≤ 195
  · exact press56 (l:=189) (u:=195) (A:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press56 (l:=196) (u:=198) (A:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower56_154 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 154 ≤ j) (hJ : j ≤ 169) (hd : j < i) (_ht : 56 ≤ k)
    (hK : k < 60) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=48) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 201 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 33 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h181 : i ≤ 181
  · exact press56 (l:=155) (u:=181) (A:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h195 : i ≤ 195
  · exact press56 (l:=182) (u:=195) (A:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h200 : i ≤ 200
  · exact press56 (l:=196) (u:=200) (A:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press56 (l:=201) (u:=201) (A:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

private theorem lower56_170 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 170 ≤ j) (hJ : j ≤ 189) (hd : j < i) (_ht : 56 ≤ k)
    (hK : k < 60) (_hg : spanGap i j < 840)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=52) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  have hU : i ≤ 205 := by
    by_contra! hx
    have he := (Rows60.exact_price hn.gate hd.le).1
    have h₁ : 17 ≤ i-j := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    have h₃ := Nat.add_le_add_right hJ 1
    have h₄ := Nat.mul_le_mul h₃ h₃
    have hh := cap hp hr hs hS hn
    unfold spanGap at _hg
    omega
  by_cases h193 : i ≤ 193
  · exact press56 (l:=171) (u:=193) (A:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  by_cases h203 : i ≤ 203
  · exact press56 (l:=194) (u:=203) (A:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn
  exact press56 (l:=204) (u:=205) (A:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hJ (by decide) (by decide +kernel) hK hd.le hn

theorem spread56 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hk : 56 ≤ k) (hK : k < 60)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    116 ≤ j ∧ 840 ≤ spanGap i j := by
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hj : 116 ≤ j := by
    by_contra! ht
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hx := Nat.mul_le_mul (show j+1 ≤ 116 by omega) (show j+1 ≤ 116 by omega)
    omega
  refine ⟨hj,?_⟩
  by_contra! hg
  by_cases h126 : j ≤ 126
  · exact lower56_116 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h132 : j ≤ 132
  · exact lower56_127 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h141 : j ≤ 141
  · exact lower56_133 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h153 : j ≤ 153
  · exact lower56_142 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  by_cases h169 : j ≤ 169
  · exact lower56_154 hp hr hs hS (by omega) (by omega) hd hk hK hg hn
  exact lower56_170 hp hr hs hS (by omega) (by omega) hd hk hK hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
