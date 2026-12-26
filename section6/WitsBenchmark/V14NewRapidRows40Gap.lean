/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows40Windows
public import WitsBenchmark.V14CP49Uniform
public import WitsBenchmark.V14NewRapidRows60Closed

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
open FineGate.Force.Curved.CutBills
open Calc.BackProof.Rows40Window

private theorem pressure_upper {z l u h K : ℕ}
    (hw : β=(6:ℝ)/40) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h) (hd : j ≤ i)
    (hx : 8800+(h+1)*(h+1) ≤ 400*K+(l-h)*(l-h)) (hr : K ≤ FineGate.Force.Curved.Rows60Fine.budget z l u 6 h)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he := (Rows60.exact_price hn.gate hd).1
  have h₁ : l-h ≤ i-j := by omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have hk : k < K := by omega
  exact FineGate.Force.Curved.Rows60Fine.discard hl hi hu hw hm hz hj hr hk (fromCell hn)

private theorem bill_upper {l u x h z d g t m' n' : ℕ}
    (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60) (hj : x ≤ j) (hj' : 101 ≤ j) (hh : j ≤ h)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u)
    (hbill : Calc.Quick.Bill s 6 j m' n' t)
    (he : Calc.BackProof.Section 40 x 6 t l u h z d g)
    (hc : RowCode s m L β ξ c) (hn : Necessary p false s i j k m L β ξ c y w) :
    False := by
  cases hc with
  | short h => omega
  | medium h => omega
  | long h => omega
  | middle _ _ =>
    have hx : Necessary p false s i j k ((FineGate.Force.Curved.CutBills.width 6:ℝ)/40) (FineGate.Force.Curved.CutBills.span s 6) ((6:ℝ)/40)
        (FineGate.Force.Curved.CutBills.shift 6) (FineGate.Force.Curved.CutBills.pad 6) y w := by
      norm_num [FineGate.Force.Curved.CutBills.width,FineGate.Force.Curved.CutBills.span,FineGate.Force.Curved.CutBills.shift,FineGate.Force.Curved.CutBills.pad] at hn ⊢
      exact hn
    exact not_le_of_gt (FineGate.Force.Curved.CutBills.price hp hbill hx)
      (FineGate.Force.Curved.CutBills.lower hp hs hj hj' hl hi hu hh he hx)
  | late h => omega

private theorem forward146 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 146 ≤ j) (hJ : j ≤ 179) (hd : j < i) (hg : spanGap i j < 800)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,_,hb⟩ := clock2 s hs (by omega) j (by omega) (by omega)
  unfold spanGap at hg
  by_cases h172 : i ≤ 172
  · exact bill_upper hp hs hS hj (by omega) hJ (by decide)
      (by omega) (by omega) hb region146_147 hr hn
  by_cases h186 : i ≤ 186
  · exact bill_upper hp hs hS hj (by omega) hJ (by decide)
      (by omega) (by omega) hb region146_173 hr hn
  by_cases h192 : i ≤ 192
  · exact bill_upper hp hs hS hj (by omega) hJ (by decide)
      (by omega) (by omega) hb region146_187 hr hn
  by_cases h194 : i ≤ 194
  · exact bill_upper hp hs hS hj (by omega) hJ (by decide)
      (by omega) (by omega) hb region146_193 hr hn
  exact bill_upper hp hs hS hj (by omega) hJ (by decide)
      (by omega) (by omega) hb region146_195 hr hn

private theorem forward180 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 180 ≤ j) (hJ : j ≤ 185) (hd : j < i) (hg : spanGap i j < 800)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,_,hb⟩ := clock2 s hs (by omega) j (by omega) (by omega)
  unfold spanGap at hg
  exact bill_upper hp hs hS hj (by omega) hJ (by decide)
      (by omega) (by omega) hb region180_181 hr hn

private theorem forward186 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 186 ≤ j) (hJ : j ≤ 189) (hd : j < i) (hg : spanGap i j < 800)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,_,hb⟩ := clock3 s hs (by omega) j (by omega) (by omega)
  unfold spanGap at hg
  exact bill_upper hp hs hS hj (by omega) hJ (by decide)
      (by omega) (by omega) hb region186_187 hr hn

private theorem forward131 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 131 ≤ j) (hJ : j ≤ 143) (hd : j < i) (hg : spanGap i j < 800)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=42) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg
  by_cases h152 : i ≤ 152
  · exact pressure_upper (l:=132) (u:=152) (K:=74) hw hm
      (by decide) (by decide) (by omega) (by omega) hJ (by omega)
      (by decide) (by decide +kernel) hn
  by_cases h169 : i ≤ 169
  · exact pressure_upper (l:=153) (u:=169) (K:=74) hw hm
      (by decide) (by decide) (by omega) (by omega) hJ (by omega)
      (by decide) (by decide +kernel) hn
  by_cases h178 : i ≤ 178
  · exact pressure_upper (l:=170) (u:=178) (K:=73) hw hm
      (by decide) (by decide) (by omega) (by omega) hJ (by omega)
      (by decide) (by decide +kernel) hn
  by_cases h183 : i ≤ 183
  · exact pressure_upper (l:=179) (u:=183) (K:=71) hw hm
      (by decide) (by decide) (by omega) (by omega) hJ (by omega)
      (by decide) (by decide +kernel) hn
  by_cases h186 : i ≤ 186
  · exact pressure_upper (l:=184) (u:=186) (K:=70) hw hm
      (by decide) (by decide) (by omega) (by omega) hJ (by omega)
      (by decide) (by decide +kernel) hn
  by_cases h187 : i ≤ 187
  · exact pressure_upper (l:=187) (u:=187) (K:=69) hw hm
      (by decide) (by decide) (by omega) (by omega) hJ (by omega)
      (by decide) (by decide +kernel) hn
  exact pressure_upper (l:=188) (u:=188) (K:=69) hw hm
      (by decide) (by decide) (by omega) (by omega) hJ (by omega)
      (by decide) (by decide +kernel) hn

private theorem forward144 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hj : 144 ≤ j) (hJ : j ≤ 145) (hd : j < i) (hg : spanGap i j < 800)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hw : β=(6:ℝ)/40 := by cases hr <;> first | omega | norm_num
  obtain ⟨_,hm⟩ := row_credit (w:=76) (q:=45) (n:=2) hp hr hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg
  by_cases h166 : i ≤ 166
  · exact pressure_upper (l:=145) (u:=166) (K:=76) hw hm
      (by decide) (by decide) (by omega) (by omega) hJ (by omega)
      (by decide) (by decide +kernel) hn
  by_cases h180 : i ≤ 180
  · exact pressure_upper (l:=167) (u:=180) (K:=75) hw hm
      (by decide) (by decide) (by omega) (by omega) hJ (by omega)
      (by decide) (by decide +kernel) hn
  by_cases h187 : i ≤ 187
  · exact pressure_upper (l:=181) (u:=187) (K:=73) hw hm
      (by decide) (by decide) (by omega) (by omega) hJ (by omega)
      (by decide) (by decide +kernel) hn
  exact pressure_upper (l:=188) (u:=189) (K:=71) hw hm
      (by decide) (by decide) (by omega) (by omega) hJ (by omega)
      (by decide) (by decide +kernel) hn

theorem high_span (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hk : 65 ≤ k) (hn : Necessary p false s i j k m L β ξ c y w) :
    131 ≤ j ∧ 800 ≤ spanGap i j := by
  have hd := universal_rows hp hS hr hn
  have hJ := (row_edges hp hS hr hn).2.2.2
  have hj : 131 ≤ j := by
    by_contra! ht
    have he := (Rows60.exact_price hn.gate hd.le).1
    have hx := Nat.mul_le_mul (show j+1 ≤ 131 by omega) (show j+1 ≤ 131 by omega)
    omega
  refine ⟨hj,?_⟩
  by_contra! hg
  by_cases h143 : j ≤ 143
  · exact forward131 hp hr hs hS hj h143 hd hg hn
  by_cases h145 : j ≤ 145
  · exact forward144 hp hr hs hS (by omega) h145 hd hg hn
  by_cases h179 : j ≤ 179
  · exact forward146 hp hr hs hS (by omega) h179 hd hg hn
  by_cases h185 : j ≤ 185
  · exact forward180 hp hr hs hS (by omega) h185 hd hg hn
  exact forward186 hp hr hs hS (by omega) hJ hd hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
