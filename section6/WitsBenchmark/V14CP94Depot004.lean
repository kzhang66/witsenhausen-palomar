/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP94Depot002

@[expose] public section

/- V14NewRapidAngle -/
section

noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open GateCount
set_option maxHeartbeats 360000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u a h g d : ℕ} {m L β ξ c y v : ℝ} {next : Bool}

/-- d is in fortieths, g in two-hundredths. Both are lower bounds.
The gap inequality uses the weaker uniform slope 0.20. -/
def Position (d g i j : ℕ) : Prop :=
  j + d ≤ i ∧ g + (j+1) < 5*i

def Broad (s : ℕ) (m : ℝ) :=
  37 ≤ s ∨ 28 ≤ s ∧ 2.7 ≤ m ∨ 19 ≤ s ∧ 3.65 ≤ m

theorem broad_wide (hs : Broad s m) : WideEnough s m := by
  rcases hs with h|⟨h,h'⟩|⟨h,h'⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨by omega,h'⟩)
  exact Or.inr (Or.inr ⟨by omega,h'⟩)

/-- In the negative D branch the upper effort uses (i-j)².
For i≥101 and 118≤j≤229, 4j²−5(j−101)² is already above 54000. -/
theorem signed_gate (hg : priceGate i j k) (hi : 101 ≤ i) (hj : j ≤ 229)
    (hk : k < 27) (ha : h ≥ 117) (hu : 54000+5*d^2 ≤ 4*(h+1)^2)
    (hx : g+1 < 4*(h+1)+5*d) (hm : ¬ Position d g i j) :
    j ≤ h := by
  by_contra! hj'
  have hh : 4*(j:ℤ)^2 < 2000*((k:ℤ)+1)+
      5*(if 0 ≤ (i:ℤ)-j then ((i:ℤ)-j+1)^2 else ((i:ℤ)-j)^2) := hg.2.2
  have hk' : (k:ℤ) ≤ 26 := by omega
  by_cases hn : j ≤ i
  · have hd : i < j+d := by unfold Position at hm;omega
    rw [if_pos (by omega : 0 ≤ (i:ℤ)-j)] at hh
    have hb := pow_le_pow_left₀ (by omega : 0 ≤ (i:ℤ)-j+1)
      (by omega : (i:ℤ)-j+1 ≤ d) 2
    have ht := pow_le_pow_left₀ (by omega : 0 ≤ (h:ℤ)+1)
      (by omega : (h:ℤ)+1 ≤ j) 2
    have hu' : (54000:ℤ)+5*(d:ℤ)^2 ≤ 4*((h:ℤ)+1)^2 := by exact_mod_cast hu
    linarith only [hh,hk',hb,ht,hu']
  rw [if_neg (by omega : ¬ 0 ≤ (i:ℤ)-j)] at hh
  have hb := pow_le_pow_left₀ (by omega : 0 ≤ (j:ℤ)-i)
    (by omega : (j:ℤ)-i ≤ (j:ℤ)-101) 2
  have ht := mul_nonneg (by omega : 0 ≤ (j:ℤ)-118) (by omega : 0 ≤ 892-(j:ℤ))
  linarith only [hh,hk',hb,ht]

theorem charged_line (hc : RowCode s m L β ξ c)
    (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hf : β ≤ 0.20 ∨ i+2 ≤ u) (hr : 27 ≤ lowerRisk z l u h)
    (hk : k < 27) (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  obtain ⟨_,hb,ha⟩ := row_bounds hc
  have he : val (earnings z l u) ≤ debitRows (Sharp.trialM z) β i (5*blocks l) := by
    rcases hf with h|h
    · exact earnings_le hl hi hu hb h hz
    exact whole_earnings hl hi h hb ha hz
  have hg := (lowerRisk_le (z:=z) (u:=u) hi hj hl hn.indices.2.2.2.2.1).trans
    (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  have hw := (hn.pressure _ 1 _ hm (Sharp.trialM_pos hz)
    (admissible (by omega : 100 ≤ l) hi hb) (by norm_num)).1
  have hs : (k:ℝ)+1 ≤ lowerRisk z l u h := by exact_mod_cast (show k+1 ≤ lowerRisk z l u h by omega)
  unfold floorV at hg hw
  linarith only [hg,hw,hs]

private theorem p94_21_dispose37_93 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : Broad s m) (hj : 93 ≤ j) (hh : j ≤ 113) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 76 900 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 202 := by unfold Position at hbad;omega
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 34 ≤ floorProb p s j m := by
    rcases hs with hs|⟨hs,hw⟩|⟨hs,hw⟩
    · exact (Lift.mass (s:=37) (j:=93) (w:=76) (q:=32) (n:=2) hp (by decide)
        (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=28) (j:=93) (w:=108) (q:=33) (n:=1) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=19) (j:=93) (w:=146) (q:=33) (n:=1) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h117 : i ≤ 117
  · exact charged_line (l:=101) (u:=119) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk hn
  by_cases h147 : i ≤ 147
  · exact charged_line (l:=118) (u:=149) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk hn
  by_cases h177 : i ≤ 177
  · exact charged_line (l:=148) (u:=179) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk hn
  by_cases h193 : i ≤ 193
  · exact charged_line (l:=178) (u:=195) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk hn
  by_cases h199 : i ≤ 199
  · exact charged_line (l:=194) (u:=201) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk hn
  by_cases h201 : i ≤ 201
  · exact charged_line (l:=200) (u:=203) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk hn
  exact charged_line (l:=202) (u:=204) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk hn

private theorem p94_21_dispose37_114 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : Broad s m) (hj : 114 ≤ j) (hh : j ≤ 134) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 76 900 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 209 := by unfold Position at hbad;omega
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 39 ≤ floorProb p s j m := by
    rcases hs with hs|⟨hs,hw⟩|⟨hs,hw⟩
    · exact (Lift.mass (s:=37) (j:=114) (w:=76) (q:=37) (n:=2) hp (by decide)
        (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=28) (j:=114) (w:=108) (q:=37) (n:=2) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=19) (j:=114) (w:=146) (q:=37) (n:=2) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h122 : i ≤ 122
  · exact charged_line (l:=101) (u:=124) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk hn
  by_cases h158 : i ≤ 158
  · exact charged_line (l:=123) (u:=160) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk hn
  by_cases h189 : i ≤ 189
  · exact charged_line (l:=159) (u:=191) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk hn
  by_cases h203 : i ≤ 203
  · exact charged_line (l:=190) (u:=205) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk hn
  by_cases h207 : i ≤ 207
  · exact charged_line (l:=204) (u:=209) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk hn
  by_cases h208 : i ≤ 208
  · exact charged_line (l:=208) (u:=210) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk hn
  exact charged_line (l:=209) (u:=211) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk hn

private theorem p94_21_dispose37_135 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : Broad s m) (hj : 135 ≤ j) (hh : j ≤ 141) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 76 900 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 216 := by unfold Position at hbad;omega
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 44 ≤ floorProb p s j m := by
    rcases hs with hs|⟨hs,hw⟩|⟨hs,hw⟩
    · exact (Lift.mass (s:=37) (j:=135) (w:=76) (q:=42) (n:=2) hp (by decide)
        (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=28) (j:=135) (w:=108) (q:=42) (n:=2) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=19) (j:=135) (w:=146) (q:=41) (n:=3) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h129 : i ≤ 129
  · exact charged_line (l:=101) (u:=131) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk hn
  by_cases h172 : i ≤ 172
  · exact charged_line (l:=130) (u:=174) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk hn
  by_cases h201 : i ≤ 201
  · exact charged_line (l:=173) (u:=203) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk hn
  by_cases h212 : i ≤ 212
  · exact charged_line (l:=202) (u:=214) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk hn
  by_cases h215 : i ≤ 215
  · exact charged_line (l:=213) (u:=217) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk hn
  exact charged_line (l:=216) (u:=218) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk hn

private theorem p94_21_dispose37_142 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : Broad s m) (hj : 142 ≤ j) (hh : j ≤ 143) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 76 900 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 218 := by unfold Position at hbad;omega
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 45 ≤ floorProb p s j m := by
    rcases hs with hs|⟨hs,hw⟩|⟨hs,hw⟩
    · exact (Lift.mass (s:=37) (j:=142) (w:=76) (q:=43) (n:=2) hp (by decide)
        (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=28) (j:=142) (w:=108) (q:=43) (n:=2) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=19) (j:=142) (w:=146) (q:=42) (n:=3) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h130 : i ≤ 130
  · exact charged_line (l:=101) (u:=132) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk hn
  by_cases h174 : i ≤ 174
  · exact charged_line (l:=131) (u:=176) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk hn
  by_cases h203 : i ≤ 203
  · exact charged_line (l:=175) (u:=205) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk hn
  by_cases h214 : i ≤ 214
  · exact charged_line (l:=204) (u:=216) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk hn
  by_cases h217 : i ≤ 217
  · exact charged_line (l:=215) (u:=219) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk hn
  exact charged_line (l:=218) (u:=220) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inr (by omega)) (by decide +kernel) hk hn

theorem move37 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : Broad s m) (hj : 93 ≤ j) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) : Position 76 900 i j := by
  by_contra hh
  have hu : j ≤ 143 := signed_gate hn.gate hn.indices.2.1 hn.indices.2.2.2.2.1 hk
    (by decide) (by decide) (by decide) hh
  by_cases h113 : j ≤ 113
  · exact p94_21_dispose37_93 hp hc hs (by omega) h113 hk hn hh
  by_cases h134 : j ≤ 134
  · exact p94_21_dispose37_114 hp hc hs (by omega) h134 hk hn hh
  by_cases h141 : j ≤ 141
  · exact p94_21_dispose37_135 hp hc hs (by omega) h141 hk hn hh
  exact p94_21_dispose37_142 hp hc hs (by omega) hu hk hn hh

private theorem p94_21_dispose40_93 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 40 ≤ s) (hj : 93 ≤ j) (hh : j ≤ 108) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 79 920 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 205 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=76) (q:=34) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h122 : i ≤ 122
  · exact charged_line (l:=101) (u:=122) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h157 : i ≤ 157
  · exact charged_line (l:=123) (u:=157) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h187 : i ≤ 187
  · exact charged_line (l:=158) (u:=187) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h201 : i ≤ 201
  · exact charged_line (l:=188) (u:=201) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=202) (u:=205) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose40_109 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 40 ≤ s) (hj : 109 ≤ j) (hh : j ≤ 132) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 79 920 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 210 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=76) (q:=37) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h124 : i ≤ 124
  · exact charged_line (l:=101) (u:=124) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h162 : i ≤ 162
  · exact charged_line (l:=125) (u:=162) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h193 : i ≤ 193
  · exact charged_line (l:=163) (u:=193) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h206 : i ≤ 206
  · exact charged_line (l:=194) (u:=206) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=207) (u:=210) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose40_133 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 40 ≤ s) (hj : 133 ≤ j) (hh : j ≤ 142) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 79 920 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 220 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=76) (q:=43) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h132 : i ≤ 132
  · exact charged_line (l:=101) (u:=132) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h178 : i ≤ 178
  · exact charged_line (l:=133) (u:=178) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h207 : i ≤ 207
  · exact charged_line (l:=179) (u:=207) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h217 : i ≤ 217
  · exact charged_line (l:=208) (u:=217) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=218) (u:=220) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose40_143 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 40 ≤ s) (hj : 143 ≤ j) (hh : j ≤ 145) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 79 920 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 223 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=76) (q:=45) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h134 : i ≤ 134
  · exact charged_line (l:=101) (u:=134) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h182 : i ≤ 182
  · exact charged_line (l:=135) (u:=182) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h211 : i ≤ 211
  · exact charged_line (l:=183) (u:=211) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h220 : i ≤ 220
  · exact charged_line (l:=212) (u:=220) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=221) (u:=223) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

theorem move40 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 40 ≤ s) (hj : 93 ≤ j) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) : Position 79 920 i j := by
  by_contra hh
  have hu : j ≤ 145 := signed_gate hn.gate hn.indices.2.1 hn.indices.2.2.2.2.1 hk
    (by decide) (by decide) (by decide) hh
  by_cases h108 : j ≤ 108
  · exact p94_21_dispose40_93 hp hc hs (by omega) h108 hk hn hh
  by_cases h132 : j ≤ 132
  · exact p94_21_dispose40_109 hp hc hs (by omega) h132 hk hn hh
  by_cases h142 : j ≤ 142
  · exact p94_21_dispose40_133 hp hc hs (by omega) h142 hk hn hh
  exact p94_21_dispose40_143 hp hc hs (by omega) hu hk hn hh

private theorem p94_21_dispose50_93 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 50 ≤ s) (hj : 93 ≤ j) (hh : j ≤ 119) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 83 940 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 212 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=76) (q:=38) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h127 : i ≤ 127
  · exact charged_line (l:=101) (u:=127) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h167 : i ≤ 167
  · exact charged_line (l:=128) (u:=167) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h197 : i ≤ 197
  · exact charged_line (l:=168) (u:=197) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h208 : i ≤ 208
  · exact charged_line (l:=198) (u:=208) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=209) (u:=212) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose50_120 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 50 ≤ s) (hj : 120 ≤ j) (hh : j ≤ 139) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 83 940 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 221 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=76) (q:=45) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h134 : i ≤ 134
  · exact charged_line (l:=101) (u:=134) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h181 : i ≤ 181
  · exact charged_line (l:=135) (u:=181) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h210 : i ≤ 210
  · exact charged_line (l:=182) (u:=210) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h219 : i ≤ 219
  · exact charged_line (l:=211) (u:=219) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=220) (u:=221) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose50_140 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 50 ≤ s) (hj : 140 ≤ j) (hh : j ≤ 146) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 83 940 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 228 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=76) (q:=50) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h141 : i ≤ 141
  · exact charged_line (l:=101) (u:=141) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h194 : i ≤ 194
  · exact charged_line (l:=142) (u:=194) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h220 : i ≤ 220
  · exact charged_line (l:=195) (u:=220) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=221) (u:=228) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose50_147 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 50 ≤ s) (hj : 147 ≤ j) (hh : j ≤ 147) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 83 940 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 229 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=76) (q:=52) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h142 : i ≤ 142
  · exact charged_line (l:=101) (u:=142) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h196 : i ≤ 196
  · exact charged_line (l:=143) (u:=196) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h222 : i ≤ 222
  · exact charged_line (l:=197) (u:=222) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=223) (u:=229) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose50_148 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 50 ≤ s) (hj : 148 ≤ j) (hh : j ≤ 148) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 83 940 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 230 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=76) (q:=52) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h144 : i ≤ 144
  · exact charged_line (l:=101) (u:=144) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h198 : i ≤ 198
  · exact charged_line (l:=145) (u:=198) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h224 : i ≤ 224
  · exact charged_line (l:=199) (u:=224) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=225) (u:=230) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

theorem move50 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 50 ≤ s) (hj : 93 ≤ j) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) : Position 83 940 i j := by
  by_contra hh
  have hu : j ≤ 148 := signed_gate hn.gate hn.indices.2.1 hn.indices.2.2.2.2.1 hk
    (by decide) (by decide) (by decide) hh
  by_cases h119 : j ≤ 119
  · exact p94_21_dispose50_93 hp hc hs (by omega) h119 hk hn hh
  by_cases h139 : j ≤ 139
  · exact p94_21_dispose50_120 hp hc hs (by omega) h139 hk hn hh
  by_cases h146 : j ≤ 146
  · exact p94_21_dispose50_140 hp hc hs (by omega) h146 hk hn hh
  by_cases h147 : j ≤ 147
  · exact p94_21_dispose50_147 hp hc hs (by omega) h147 hk hn hh
  exact p94_21_dispose50_148 hp hc hs (by omega) hu hk hn hh

private theorem p94_21_dispose60_93 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hj : 93 ≤ j) (hh : j ≤ 113) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 93 1020 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 226 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=48) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h143 : i ≤ 143
  · exact charged_line (l:=101) (u:=143) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h195 : i ≤ 195
  · exact charged_line (l:=144) (u:=195) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h219 : i ≤ 219
  · exact charged_line (l:=196) (u:=219) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=220) (u:=226) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose60_114 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hj : 114 ≤ j) (hh : j ≤ 141) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 93 1020 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 233 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=53) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h147 : i ≤ 147
  · exact charged_line (l:=101) (u:=147) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h202 : i ≤ 202
  · exact charged_line (l:=148) (u:=202) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h226 : i ≤ 226
  · exact charged_line (l:=203) (u:=226) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=227) (u:=233) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose60_142 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hj : 142 ≤ j) (hh : j ≤ 151) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 93 1020 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 243 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=61) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h155 : i ≤ 155
  · exact charged_line (l:=101) (u:=155) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h215 : i ≤ 215
  · exact charged_line (l:=156) (u:=215) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h238 : i ≤ 238
  · exact charged_line (l:=216) (u:=238) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=239) (u:=243) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose60_152 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hj : 152 ≤ j) (hh : j ≤ 155) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 93 1020 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 247 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=64) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h158 : i ≤ 158
  · exact charged_line (l:=101) (u:=158) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h219 : i ≤ 219
  · exact charged_line (l:=159) (u:=219) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h241 : i ≤ 241
  · exact charged_line (l:=220) (u:=241) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=242) (u:=247) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

theorem move60 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hj : 93 ≤ j) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) : Position 93 1020 i j := by
  by_contra hh
  have hu : j ≤ 155 := signed_gate hn.gate hn.indices.2.1 hn.indices.2.2.2.2.1 hk
    (by decide) (by decide) (by decide) hh
  by_cases h113 : j ≤ 113
  · exact p94_21_dispose60_93 hp hc hs (by omega) h113 hk hn hh
  by_cases h141 : j ≤ 141
  · exact p94_21_dispose60_114 hp hc hs (by omega) h141 hk hn hh
  by_cases h151 : j ≤ 151
  · exact p94_21_dispose60_142 hp hc hs (by omega) h151 hk hn hh
  exact p94_21_dispose60_152 hp hc hs (by omega) hu hk hn hh

private theorem p94_21_dispose75_93 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 75 ≤ s) (hj : 93 ≤ j) (hh : j ≤ 108) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 100 1080 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 237 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=55) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h153 : i ≤ 153
  · exact charged_line (l:=101) (u:=153) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h210 : i ≤ 210
  · exact charged_line (l:=154) (u:=210) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h231 : i ≤ 231
  · exact charged_line (l:=211) (u:=231) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=232) (u:=237) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose75_109 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 75 ≤ s) (hj : 109 ≤ j) (hh : j ≤ 133) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 100 1080 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 242 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=60) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h156 : i ≤ 156
  · exact charged_line (l:=101) (u:=156) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h215 : i ≤ 215
  · exact charged_line (l:=157) (u:=215) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h237 : i ≤ 237
  · exact charged_line (l:=216) (u:=237) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=238) (u:=242) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose75_134 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 75 ≤ s) (hj : 134 ≤ j) (hh : j ≤ 152) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 100 1080 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 251 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=68) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h162 : i ≤ 162
  · exact charged_line (l:=101) (u:=162) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h225 : i ≤ 225
  · exact charged_line (l:=163) (u:=225) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h246 : i ≤ 246
  · exact charged_line (l:=226) (u:=246) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=247) (u:=251) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose75_153 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 75 ≤ s) (hj : 153 ≤ j) (hh : j ≤ 159) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 100 1080 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 258 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=74) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h168 : i ≤ 168
  · exact charged_line (l:=101) (u:=168) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h234 : i ≤ 234
  · exact charged_line (l:=169) (u:=234) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h254 : i ≤ 254
  · exact charged_line (l:=235) (u:=254) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=255) (u:=258) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose75_160 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 75 ≤ s) (hj : 160 ≤ j) (hh : j ≤ 161) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 100 1080 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 260 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=76) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h170 : i ≤ 170
  · exact charged_line (l:=101) (u:=170) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h237 : i ≤ 237
  · exact charged_line (l:=171) (u:=237) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h257 : i ≤ 257
  · exact charged_line (l:=238) (u:=257) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=258) (u:=260) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

theorem move75 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 75 ≤ s) (hj : 93 ≤ j) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) : Position 100 1080 i j := by
  by_contra hh
  have hu : j ≤ 161 := signed_gate hn.gate hn.indices.2.1 hn.indices.2.2.2.2.1 hk
    (by decide) (by decide) (by decide) hh
  by_cases h108 : j ≤ 108
  · exact p94_21_dispose75_93 hp hc hs (by omega) h108 hk hn hh
  by_cases h133 : j ≤ 133
  · exact p94_21_dispose75_109 hp hc hs (by omega) h133 hk hn hh
  by_cases h152 : j ≤ 152
  · exact p94_21_dispose75_134 hp hc hs (by omega) h152 hk hn hh
  by_cases h159 : j ≤ 159
  · exact p94_21_dispose75_153 hp hc hs (by omega) h159 hk hn hh
  exact p94_21_dispose75_160 hp hc hs (by omega) hu hk hn hh

private theorem p94_21_dispose90_93 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 90 ≤ s) (hj : 93 ≤ j) (hh : j ≤ 113) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 107 1120 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 246 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=62) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h161 : i ≤ 161
  · exact charged_line (l:=101) (u:=161) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h221 : i ≤ 221
  · exact charged_line (l:=162) (u:=221) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h241 : i ≤ 241
  · exact charged_line (l:=222) (u:=241) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=242) (u:=246) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose90_114 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 90 ≤ s) (hj : 114 ≤ j) (hh : j ≤ 147) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 107 1120 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 253 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=69) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h165 : i ≤ 165
  · exact charged_line (l:=101) (u:=165) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h229 : i ≤ 229
  · exact charged_line (l:=166) (u:=229) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h249 : i ≤ 249
  · exact charged_line (l:=230) (u:=249) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=250) (u:=253) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose90_148 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 90 ≤ s) (hj : 148 ≤ j) (hh : j ≤ 160) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 107 1120 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 266 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=82) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h176 : i ≤ 176
  · exact charged_line (l:=101) (u:=176) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h244 : i ≤ 244
  · exact charged_line (l:=177) (u:=244) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h263 : i ≤ 263
  · exact charged_line (l:=245) (u:=263) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=264) (u:=266) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose90_161 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 90 ≤ s) (hj : 161 ≤ j) (hh : j ≤ 165) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 107 1120 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 271 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=86) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h180 : i ≤ 180
  · exact charged_line (l:=101) (u:=180) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h249 : i ≤ 249
  · exact charged_line (l:=181) (u:=249) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h268 : i ≤ 268
  · exact charged_line (l:=250) (u:=268) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=269) (u:=271) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose90_166 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 90 ≤ s) (hj : 166 ≤ j) (hh : j ≤ 166) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 107 1120 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 272 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=88) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h182 : i ≤ 182
  · exact charged_line (l:=101) (u:=182) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h252 : i ≤ 252
  · exact charged_line (l:=183) (u:=252) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h270 : i ≤ 270
  · exact charged_line (l:=253) (u:=270) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=271) (u:=272) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

theorem move90 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 90 ≤ s) (hj : 93 ≤ j) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) : Position 107 1120 i j := by
  by_contra hh
  have hu : j ≤ 166 := signed_gate hn.gate hn.indices.2.1 hn.indices.2.2.2.2.1 hk
    (by decide) (by decide) (by decide) hh
  by_cases h113 : j ≤ 113
  · exact p94_21_dispose90_93 hp hc hs (by omega) h113 hk hn hh
  by_cases h147 : j ≤ 147
  · exact p94_21_dispose90_114 hp hc hs (by omega) h147 hk hn hh
  by_cases h160 : j ≤ 160
  · exact p94_21_dispose90_148 hp hc hs (by omega) h160 hk hn hh
  by_cases h165 : j ≤ 165
  · exact p94_21_dispose90_161 hp hc hs (by omega) h165 hk hn hh
  exact p94_21_dispose90_166 hp hc hs (by omega) hu hk hn hh

private theorem p94_21_dispose100_93 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 100 ≤ s) (hj : 93 ≤ j) (hh : j ≤ 118) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 111 1140 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 251 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=67) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h166 : i ≤ 166
  · exact charged_line (l:=101) (u:=166) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h228 : i ≤ 228
  · exact charged_line (l:=167) (u:=228) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h247 : i ≤ 247
  · exact charged_line (l:=229) (u:=247) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=248) (u:=251) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose100_119 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 100 ≤ s) (hj : 119 ≤ j) (hh : j ≤ 151) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 111 1140 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 261 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=77) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h172 : i ≤ 172
  · exact charged_line (l:=101) (u:=172) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h238 : i ≤ 238
  · exact charged_line (l:=173) (u:=238) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h257 : i ≤ 257
  · exact charged_line (l:=239) (u:=257) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=258) (u:=261) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose100_152 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 100 ≤ s) (hj : 152 ≤ j) (hh : j ≤ 164) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 111 1140 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 274 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=89) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h183 : i ≤ 183
  · exact charged_line (l:=101) (u:=183) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h253 : i ≤ 253
  · exact charged_line (l:=184) (u:=253) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h271 : i ≤ 271
  · exact charged_line (l:=254) (u:=271) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=272) (u:=274) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose100_165 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 100 ≤ s) (hj : 165 ≤ j) (hh : j ≤ 169) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 111 1140 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 279 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=94) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h187 : i ≤ 187
  · exact charged_line (l:=101) (u:=187) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h258 : i ≤ 258
  · exact charged_line (l:=188) (u:=258) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h276 : i ≤ 276
  · exact charged_line (l:=259) (u:=276) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=277) (u:=279) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose100_170 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 100 ≤ s) (hj : 170 ≤ j) (hh : j ≤ 170) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 111 1140 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 280 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=96) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h189 : i ≤ 189
  · exact charged_line (l:=101) (u:=189) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h261 : i ≤ 261
  · exact charged_line (l:=190) (u:=261) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h278 : i ≤ 278
  · exact charged_line (l:=262) (u:=278) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=279) (u:=280) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

theorem move100 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 100 ≤ s) (hj : 93 ≤ j) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) : Position 111 1140 i j := by
  by_contra hh
  have hu : j ≤ 170 := signed_gate hn.gate hn.indices.2.1 hn.indices.2.2.2.2.1 hk
    (by decide) (by decide) (by decide) hh
  by_cases h118 : j ≤ 118
  · exact p94_21_dispose100_93 hp hc hs (by omega) h118 hk hn hh
  by_cases h151 : j ≤ 151
  · exact p94_21_dispose100_119 hp hc hs (by omega) h151 hk hn hh
  by_cases h164 : j ≤ 164
  · exact p94_21_dispose100_152 hp hc hs (by omega) h164 hk hn hh
  by_cases h169 : j ≤ 169
  · exact p94_21_dispose100_165 hp hc hs (by omega) h169 hk hn hh
  exact p94_21_dispose100_170 hp hc hs (by omega) hu hk hn hh

private theorem p94_21_dispose110_93 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 110 ≤ s) (hj : 93 ≤ j) (hh : j ≤ 113) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 115 1180 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 258 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=72) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h173 : i ≤ 173
  · exact charged_line (l:=101) (u:=173) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h236 : i ≤ 236
  · exact charged_line (l:=174) (u:=236) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h254 : i ≤ 254
  · exact charged_line (l:=237) (u:=254) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=255) (u:=258) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose110_114 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 110 ≤ s) (hj : 114 ≤ j) (hh : j ≤ 148) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 115 1180 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 265 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=80) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h176 : i ≤ 176
  · exact charged_line (l:=101) (u:=176) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h243 : i ≤ 243
  · exact charged_line (l:=177) (u:=243) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h261 : i ≤ 261
  · exact charged_line (l:=244) (u:=261) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=262) (u:=265) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose110_149 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 110 ≤ s) (hj : 149 ≤ j) (hh : j ≤ 165) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 115 1180 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 279 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=94) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h188 : i ≤ 188
  · exact charged_line (l:=101) (u:=188) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h259 : i ≤ 259
  · exact charged_line (l:=189) (u:=259) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h276 : i ≤ 276
  · exact charged_line (l:=260) (u:=276) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=277) (u:=279) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose110_166 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 110 ≤ s) (hj : 166 ≤ j) (hh : j ≤ 172) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 115 1180 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 286 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=101) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h193 : i ≤ 193
  · exact charged_line (l:=101) (u:=193) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h266 : i ≤ 266
  · exact charged_line (l:=194) (u:=266) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h283 : i ≤ 283
  · exact charged_line (l:=267) (u:=283) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=284) (u:=286) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose110_173 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 110 ≤ s) (hj : 173 ≤ j) (hh : j ≤ 173) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 115 1180 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 287 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=104) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h196 : i ≤ 196
  · exact charged_line (l:=101) (u:=196) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h269 : i ≤ 269
  · exact charged_line (l:=197) (u:=269) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h286 : i ≤ 286
  · exact charged_line (l:=270) (u:=286) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=287) (u:=287) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

theorem move110 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 110 ≤ s) (hj : 93 ≤ j) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) : Position 115 1180 i j := by
  by_contra hh
  have hu : j ≤ 173 := signed_gate hn.gate hn.indices.2.1 hn.indices.2.2.2.2.1 hk
    (by decide) (by decide) (by decide) hh
  by_cases h113 : j ≤ 113
  · exact p94_21_dispose110_93 hp hc hs (by omega) h113 hk hn hh
  by_cases h148 : j ≤ 148
  · exact p94_21_dispose110_114 hp hc hs (by omega) h148 hk hn hh
  by_cases h165 : j ≤ 165
  · exact p94_21_dispose110_149 hp hc hs (by omega) h165 hk hn hh
  by_cases h172 : j ≤ 172
  · exact p94_21_dispose110_166 hp hc hs (by omega) h172 hk hn hh
  exact p94_21_dispose110_173 hp hc hs (by omega) hu hk hn hh

private theorem p94_21_dispose120_93 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 120 ≤ s) (hj : 93 ≤ j) (hh : j ≤ 118) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 119 1200 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 263 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=77) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h177 : i ≤ 177
  · exact charged_line (l:=101) (u:=177) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h242 : i ≤ 242
  · exact charged_line (l:=178) (u:=242) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h259 : i ≤ 259
  · exact charged_line (l:=243) (u:=259) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=260) (u:=263) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose120_119 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 120 ≤ s) (hj : 119 ≤ j) (hh : j ≤ 155) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 119 1200 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 273 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=88) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h183 : i ≤ 183
  · exact charged_line (l:=101) (u:=183) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h252 : i ≤ 252
  · exact charged_line (l:=184) (u:=252) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h270 : i ≤ 270
  · exact charged_line (l:=253) (u:=270) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=271) (u:=273) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose120_156 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 120 ≤ s) (hj : 156 ≤ j) (hh : j ≤ 170) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 119 1200 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 288 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=104) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h195 : i ≤ 195
  · exact charged_line (l:=101) (u:=195) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h268 : i ≤ 268
  · exact charged_line (l:=196) (u:=268) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h285 : i ≤ 285
  · exact charged_line (l:=269) (u:=285) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=286) (u:=288) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose120_171 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 120 ≤ s) (hj : 171 ≤ j) (hh : j ≤ 175) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 119 1200 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 293 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=110) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h201 : i ≤ 201
  · exact charged_line (l:=101) (u:=201) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h275 : i ≤ 275
  · exact charged_line (l:=202) (u:=275) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h292 : i ≤ 292
  · exact charged_line (l:=276) (u:=292) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=293) (u:=293) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose120_176 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 120 ≤ s) (hj : 176 ≤ j) (hh : j ≤ 176) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 119 1200 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 294 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=113) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h202 : i ≤ 202
  · exact charged_line (l:=101) (u:=202) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h277 : i ≤ 277
  · exact charged_line (l:=203) (u:=277) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h293 : i ≤ 293
  · exact charged_line (l:=278) (u:=293) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=294) (u:=294) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

theorem move120 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 120 ≤ s) (hj : 93 ≤ j) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) : Position 119 1200 i j := by
  by_contra hh
  have hu : j ≤ 176 := signed_gate hn.gate hn.indices.2.1 hn.indices.2.2.2.2.1 hk
    (by decide) (by decide) (by decide) hh
  by_cases h118 : j ≤ 118
  · exact p94_21_dispose120_93 hp hc hs (by omega) h118 hk hn hh
  by_cases h155 : j ≤ 155
  · exact p94_21_dispose120_119 hp hc hs (by omega) h155 hk hn hh
  by_cases h170 : j ≤ 170
  · exact p94_21_dispose120_156 hp hc hs (by omega) h170 hk hn hh
  by_cases h175 : j ≤ 175
  · exact p94_21_dispose120_171 hp hc hs (by omega) h175 hk hn hh
  exact p94_21_dispose120_176 hp hc hs (by omega) hu hk hn hh

private theorem p94_21_dispose123_93 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 123 ≤ s) (hj : 93 ≤ j) (hh : j ≤ 107) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 121 1220 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 265 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=78) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h180 : i ≤ 180
  · exact charged_line (l:=101) (u:=180) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h245 : i ≤ 245
  · exact charged_line (l:=181) (u:=245) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h261 : i ≤ 261
  · exact charged_line (l:=246) (u:=261) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=262) (u:=265) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose123_108 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 123 ≤ s) (hj : 108 ≤ j) (hh : j ≤ 138) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 121 1220 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 271 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=84) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h183 : i ≤ 183
  · exact charged_line (l:=101) (u:=183) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h250 : i ≤ 250
  · exact charged_line (l:=184) (u:=250) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h267 : i ≤ 267
  · exact charged_line (l:=251) (u:=267) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=268) (u:=271) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose123_139 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 123 ≤ s) (hj : 139 ≤ j) (hh : j ≤ 163) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 121 1220 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 283 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=98) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h191 : i ≤ 191
  · exact charged_line (l:=101) (u:=191) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h263 : i ≤ 263
  · exact charged_line (l:=192) (u:=263) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h280 : i ≤ 280
  · exact charged_line (l:=264) (u:=280) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=281) (u:=283) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose123_164 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 123 ≤ s) (hj : 164 ≤ j) (hh : j ≤ 174) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 121 1220 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 294 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=109) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h200 : i ≤ 200
  · exact charged_line (l:=101) (u:=200) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h274 : i ≤ 274
  · exact charged_line (l:=201) (u:=274) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h291 : i ≤ 291
  · exact charged_line (l:=275) (u:=291) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=292) (u:=294) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

private theorem p94_21_dispose123_175 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 123 ≤ s) (hj : 175 ≤ j) (hh : j ≤ 178) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) (hbad : ¬ Position 121 1220 i j) : False := by
  have hi := hn.indices.2.1
  have ht : i ≤ 298 := by unfold Position at hbad;omega
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=114) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases h203 : i ≤ 203
  · exact charged_line (l:=101) (u:=203) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h279 : i ≤ 279
  · exact charged_line (l:=204) (u:=279) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  by_cases h295 : i ≤ 295
  · exact charged_line (l:=280) (u:=295) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn
  exact charged_line (l:=296) (u:=298) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (Or.inl ha) (by decide +kernel) hk hn

theorem move123 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 123 ≤ s) (hj : 93 ≤ j) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) : Position 121 1220 i j := by
  by_contra hh
  have hu : j ≤ 178 := signed_gate hn.gate hn.indices.2.1 hn.indices.2.2.2.2.1 hk
    (by decide) (by decide) (by decide) hh
  by_cases h107 : j ≤ 107
  · exact p94_21_dispose123_93 hp hc hs (by omega) h107 hk hn hh
  by_cases h138 : j ≤ 138
  · exact p94_21_dispose123_108 hp hc hs (by omega) h138 hk hn hh
  by_cases h163 : j ≤ 163
  · exact p94_21_dispose123_139 hp hc hs (by omega) h163 hk hn hh
  by_cases h174 : j ≤ 174
  · exact p94_21_dispose123_164 hp hc hs (by omega) h174 hk hn hh
  exact p94_21_dispose123_175 hp hc hs (by omega) hu hk hn hh

def stride (s : ℕ) :=
  if s < 40 then 76 else
  if s < 50 then 79 else
  if s < 60 then 83 else
  if s < 75 then 93 else
  if s < 90 then 100 else
  if s < 100 then 107 else
  if s < 110 then 111 else
  if s < 120 then 115 else
  if s < 123 then 119 else
  121

def separation (s : ℕ) :=
  if s < 40 then 900 else
  if s < 50 then 920 else
  if s < 60 then 940 else
  if s < 75 then 1020 else
  if s < 90 then 1080 else
  if s < 100 then 1120 else
  if s < 110 then 1140 else
  if s < 120 then 1180 else
  if s < 123 then 1200 else
  1220

theorem stride_min (s : ℕ) : 76 ≤ stride s := by unfold stride;split_ifs <;> decide
theorem separation_min (s : ℕ) : 900 ≤ separation s := by unfold separation;split_ifs <;> decide

theorem positioned (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : Broad s m) (hj : 66 ≤ j) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) :
    Position (stride s) (separation s) i j := by
  have h₉ := wide_over_230 hp hc (broad_wide hs) hj hn
  unfold stride separation
  by_cases h40 : s < 40
  · simp only [if_pos h40]
    exact move37 hp hc hs h₉ hk hn
  simp only [if_neg h40]
  by_cases h50 : s < 50
  · simp only [if_pos h50]
    exact move40 hp hc (by omega) h₉ hk hn
  simp only [if_neg h50]
  by_cases h60 : s < 60
  · simp only [if_pos h60]
    exact move50 hp hc (by omega) h₉ hk hn
  simp only [if_neg h60]
  by_cases h75 : s < 75
  · simp only [if_pos h75]
    exact move60 hp hc (by omega) h₉ hk hn
  simp only [if_neg h75]
  by_cases h90 : s < 90
  · simp only [if_pos h90]
    exact move75 hp hc (by omega) h₉ hk hn
  simp only [if_neg h90]
  by_cases h100 : s < 100
  · simp only [if_pos h100]
    exact move90 hp hc (by omega) h₉ hk hn
  simp only [if_neg h100]
  by_cases h110 : s < 110
  · simp only [if_pos h110]
    exact move100 hp hc (by omega) h₉ hk hn
  simp only [if_neg h110]
  by_cases h120 : s < 120
  · simp only [if_pos h120]
    exact move110 hp hc (by omega) h₉ hk hn
  simp only [if_neg h120]
  by_cases h123 : s < 123
  · simp only [if_pos h123]
    exact move120 hp hc (by omega) h₉ hk hn
  simp only [if_neg h123]
  exact move123 hp hc (by omega) h₉ hk hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewRapidTraverse -/
section

/-! Consequences of the signed price gate and the low-risk pressure certificates.
The residual predicate is equivalent to the original two-pass exclusion.
The statements for a real departure retain both the high-risk alternative and
the large positive displacement alternative. -/

noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open Parameters Local Local.Low Trace Packet Central Saving.Near GateCount Finset
set_option maxHeartbeats 24000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k d g : ℕ} {m L β ξ c y v : ℝ} {next : Bool}

def Far (s i j k : ℕ) := 60 ≤ s ∧ 214 ≤ j ∧ j+234 ≤ i ∧ k < 18

theorem far_cell (hn : Necessary p next s i j k m L β ξ c y v)
    (hi : j+234 ≤ i) : Far s i j k := by
  have hcap := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have hu := risk_max s j
  have hi' : 234 ≤ base i j := by unfold base;omega
  have hb := Nat.mul_le_mul hi' hi'
  have hj : 214 ≤ j := by
    by_contra! h
    have h' : j+1 ≤ 214 := by omega
    have he := Nat.mul_le_mul h' h'
    omega
  have hs : 60 ≤ s := by
    by_contra! h
    have hu' : riskUnits s j ≤ 6400 := by
      unfold riskUnits
      rw [if_pos h,if_pos (by omega : 198 ≤ j)]
      exact min_le_right _ _
    have hn' := hn.early h
    unfold node at hn'
    have hx : j+1 ≤ 218 := by
      have hx' : j < 218 := by exact_mod_cast (show (j:ℝ) < 218 by linarith only [hn'])
      omega
    have he := Nat.mul_le_mul hx hx
    omega
  have hj' : j+1 ≤ 230 := by have := hn.indices.2.2.2.2.1;omega
  have he := Nat.mul_le_mul hj' hj'
  exact ⟨hs,hj,hi,by omega⟩

theorem first_or_far (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : Broad s m) (hj : 66 ≤ j) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) :
    firstOK i j k ∨ Far s i j k := by
  have h₉ := wide_over_230 hp hc (broad_wide hs) hj hn
  obtain ⟨h₁,h₂⟩ := move37 hp hc hs h₉ hk hn
  rcases lt_or_ge i (j+234) with hi|hi
  · left
    refine ⟨?_,h₉,h₁,hi,hk⟩
    split <;> omega
  exact Or.inr (far_cell hn hi)

theorem first_test (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : Broad s m) (hj : 66 ≤ j) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v)
    (hx : s < 60 ∨ j < 214 ∨ 18 ≤ k) : TestOne i j k := by
  apply (first_exact i j k).mp
  rcases first_or_far hp hc hs hj hk hn with h|⟨h₁,h₂,_,h₃⟩
  · exact h
  omega

/-- In particular the short-D exception in TestTwo is impossible here.
If the remaining exception is the length ceiling alone, both indices
are forced into the final rows. -/
theorem late_second (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 75 ≤ s) (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k)
    (hn : Necessary p true s i j k m L β ξ c y v) :
    j+100 ≤ i ∧ (22 ≤ k ∨ 204 ≤ j ∧ j+225 ≤ i ∧ i < j+234) := by
  obtain ⟨_,hj,_,hu,hk⟩ := h₁
  have hi := (move75 hp hc hs hj hk hn).1
  refine ⟨hi,?_⟩
  rcases le_or_gt 22 k with he|he
  · exact Or.inl he
  have h₃ : 27*j + lengthMilli s i ≤ 27*(i+1) := by
    by_contra! h
    exact h₂ ⟨he,by intro;omega,h⟩
  have hi' : j+225 ≤ i := by
    unfold lengthMilli at h₃
    split_ifs at h₃ <;> omega
  refine Or.inr ⟨?_,hi',hu⟩
  by_contra! h
  have hcap := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have h₄ := risk_max s j
  have h₅ : 225 ≤ base i j := by unfold base;omega
  have h₆ := Nat.mul_le_mul h₅ h₅
  have h₇ : j+1 ≤ 204 := by omega
  have h₈ := Nat.mul_le_mul h₇ h₇
  omega

def Corridor (next : Bool) (s i j k : ℕ) (m : ℝ) :=
  if next then
    (Broad s m → Position (stride s) (separation s) i j) ∧
    (75 ≤ s → j+100 ≤ i ∧ (22 ≤ k ∨ 204 ≤ j ∧ j+225 ≤ i ∧ i < j+234))
  else Broad s m → 27 ≤ k ∨ Far s i j k

theorem corridor (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hj : j ∈ Ico (firstJ s) (endJ s)) (hi : i ∈ Ico 101 480)
    (hk : k ∈ Ico (Profile.start next s i j) (FineGate.hi next s i j))
    (hn : Necessary p next s i j k m L β ξ c y v) : Corridor next s i j k m := by
  have h₆ := (show 66 ≤ firstJ s by unfold firstJ;split_ifs <;> decide).trans (mem_Ico.mp hj).1
  have h₀ : lo next s i j ≤ Profile.start next s i j :=
    (le_max_left (lo next s i j) (Sharp.cut s i j)).trans
      (le_max_left (Sharp.start next s i j) (Profile.lower s i j))
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  have h := ((band_iff s i j k next).mpr
    ⟨hj,hi,mem_Ico.mpr ⟨h₀.trans hl,hu⟩⟩).2
  cases next with
  | false =>
    change ¬ firstOK i j k at h
    change Broad s m → 27 ≤ k ∨ Far s i j k
    intro hs
    rcases le_or_gt 27 k with he|he
    · exact Or.inl he
    exact Or.inr ((first_or_far hp hc hs h₆ he hn).resolve_left h)
  | true =>
    change firstOK i j k ∧ ¬ secondOK s i j k at h
    exact ⟨fun hs => positioned hp hc hs h₆ h.1.2.2.2.2 hn,
      fun hs => late_second hp hc hs h.1 h.2 hn⟩

def Remainder (p : Parameters) (next : Bool) :=
  ∀ s < 124, ∀ j ∈ Ico (firstJ s) (endJ s), ∀ i ∈ Ico 101 480,
    Profile.start next s i j < FineGate.hi next s i j →
    ∀ m L β ξ c, RowCode s m L β ξ c →
    ∀ k ∈ Ico (Profile.start next s i j) (FineGate.hi next s i j),
    Survives next s i j k m β → Corridor next s i j k m →
    ∀ y v, ¬ Necessary p next s i j k m L β ξ c y v

theorem rest_iff_remainder (hp : p.σ=5) : Rest p next ↔ Remainder p next := by
  constructor
  · intro h s hs j hj i hi he m L β ξ c hc k hk hr _
    exact h s hs j hj i hi he m L β ξ c hc k hk hr
  intro h s hs j hj i hi he m L β ξ c hc k hk hr y v hn
  exact h s hs j hj i hi he m L β ξ c hc k hk hr (corridor hp hc hj hi hk hn) y v hn

theorem blocks_iff_remainder (hp : p.σ=5) : Blocks p next ↔ Remainder p next :=
  (blocks_iff hp).trans (rest_iff_remainder hp)

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved

open MeasureTheory ProbabilityTheory Set
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near PacketEstimate
set_option maxHeartbeats 22000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s i j k d g : ℕ} {r a q u m M β ξ c x V : ℝ}

def Zone (r a : ℝ) :=
  19.25 < a ∨ 17 < a ∧ 2.7 < a-r ∨ 14.75 < a ∧ 3.65 < a-r

private theorem p94_22_broad_of_zone (hz : Zone r a) (he : a ≤ centerHi s)
    (hb : Bands a (a-r) (centerHi s) m M β ξ c) : Broad s m := by
  unfold centerHi centerLo at he
  by_cases h₁ : 19.25 < a
  · left
    by_contra! h'
    have h₂ : (s:ℝ) ≤ 36 := by exact_mod_cast (show s ≤ 36 by omega)
    linarith only [he,h₁,h₂]
  have h₂ := hb.range.2
  have h₃ : 19 ≤ s := by
    by_contra! h'
    have h₄ : (s:ℝ) ≤ 18 := by exact_mod_cast (show s ≤ 18 by omega)
    rcases hz with h|h|h
    · exact h₁ h
    · linarith only [h.1,he,h₄]
    · linarith only [h.1,he,h₄]
  rcases hb.code with ⟨_,hM,_⟩|⟨hm,hM,_⟩|⟨h₅,_⟩
  · rcases hz with h|h|h
    · exact (h₁ h).elim
    · linarith only [h.2,h₂,hM]
    · linarith only [h.2,h₂,hM]
  · right;left
    refine ⟨?_,hm.ge⟩
    by_contra! h'
    have h₄ : (s:ℝ) ≤ 27 := by exact_mod_cast (show s ≤ 27 by omega)
    rcases hz with h|h|h
    · exact h₁ h
    · linarith only [h.1,he,h₄]
    · linarith only [h.2,h₂,hM]
  rcases h₅ with ⟨hm,_⟩|⟨_,ha⟩
  · exact Or.inr (Or.inr ⟨h₃,hm.ge⟩)
  linarith only [ha,h₁]

theorem convert_position (h : Position d g i j)
    (hh : TieBox i j k q (u-(a+q)) V) (hg : gapFloor i j ≤ u-x) :
    (d:ℝ)/40 ≤ u-(a+q) ∧ (g:ℝ)/200 < u-x := by
  obtain ⟨hd,hs⟩ := h
  constructor
  · apply le_trans _ hh.dCell.1
    have hd' : (j:ℝ)+d ≤ i := by exact_mod_cast hd
    unfold floorD node
    linarith only [hd']
  have hs' : g < spanGap i j := by unfold spanGap;omega
  have hx := (span_lower hh.signal.1 hh.offset.2).trans hg
  exact lt_of_lt_of_le (div_lt_div_of_pos_right (Nat.cast_lt.mpr hs') (by norm_num)) hx

/-- The high-risk and remote-displacement alternatives remain explicit.
The variable r denotes the preceding boundary, so this boundary is a+q. -/
def JumpOrRisk (T f : ℝ → ℝ) (a q u : ℝ) :=
  2.325 ≤ q ∧
  (0.27 ≤ f u ∨
   (1.9 ≤ u-(a+q) ∧ 4.5 < u-leftSignal T (a+q) ∧
    (25 ≤ a → 2.325 ≤ u-(a+q) ∧ 5.1 < u-leftSignal T (a+q)) ∧
    (28.75 < a → 2.5 ≤ u-(a+q) ∧ 5.4 < u-leftSignal T (a+q)) ∧
    (40.75 < a → 3.025 ≤ u-(a+q) ∧ 6.1 < u-leftSignal T (a+q)) ∧
    (u-(a+q) < 5.85 ∨ (25 ≤ a ∧ 5.35 ≤ q ∧ f u < 0.18))))

theorem jump_or_risk (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41) (hz : Zone r a)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    JumpOrRisk T (R (p.fit T)) a q u := by
  have ha' : 11.80 < a := by
    rcases hz with h|h|h
    · linarith only [h]
    · linarith only [h.1]
    · linarith only [h.1]
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [ha'] : 10 ≤ a) ha
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have row := row_code hb h₄ h₆
  have hd := p94_22_broad_of_zone hz he.2 hb
  obtain ⟨i,j,k,hh,hg,_⟩ := every_candidate hc hi.risk hq hu
  have hn := necessary ht hp hk hi ho hs he hb h₆ (automatic_marks hi ha') hq hu hc hh
    (next:=false) (by simp)
  have hj := first_possible (active_cell ht hi.risk hq hc hh hn)
  have hj' : 66 ≤ j := (show 66 ≤ firstJ s by unfold firstJ;split_ifs <;> decide).trans hj
  have h₉ := wide_over_230 hp row (broad_wide hd) hj' hn
  have scale (n : ℕ) (hu' : n ≤ j) : (n:ℝ)/40 ≤ q :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hu') (by norm_num : (0:ℝ) ≤ 40)).trans hh.qCell.1
  refine ⟨le_trans (by norm_num) (scale 93 h₉),?_⟩
  rcases le_or_gt 27 k with hv|hv
  · left
    have he' : (27:ℝ) ≤ k := by exact_mod_cast hv
    have hv' := hh.vCell.1
    unfold floorV at hv'
    linarith only [he',hv']
  right
  have phase (n : ℕ) (h : 10+(n:ℝ)/4 < a) : n ≤ s := by
    by_contra! ht'
    have h₀ := he.2
    unfold centerHi centerLo at h₀
    have hs' : (s:ℝ)+1 ≤ n := by exact_mod_cast (show s+1 ≤ n from ht')
    linarith only [h₀,h,hs']
  obtain ⟨hD,hG⟩ := convert_position (move37 hp row hd h₉ hv hn) hh hg
  refine ⟨le_trans (by norm_num) hD,lt_of_le_of_lt (by norm_num) hG,?_,?_,?_,?_⟩
  · intro ha₀
    have hs' : 60 ≤ s := le_of_not_gt fun h => not_lt.mpr ha₀ (h₆.mp h)
    obtain ⟨hD',hG'⟩ := convert_position (move60 hp row hs' h₉ hv hn) hh hg
    exact ⟨le_trans (by norm_num) hD',lt_of_le_of_lt (by norm_num) hG'⟩
  · intro ha₀
    have hs' := phase 75 (by norm_num;linarith only [ha₀])
    obtain ⟨hD',hG'⟩ := convert_position (move75 hp row hs' h₉ hv hn) hh hg
    exact ⟨le_trans (by norm_num) hD',lt_of_le_of_lt (by norm_num) hG'⟩
  · intro ha₀
    have hs' := phase 123 (by norm_num;linarith only [ha₀])
    obtain ⟨hD',hG'⟩ := convert_position (move123 hp row hs' h₉ hv hn) hh hg
    exact ⟨le_trans (by norm_num) hD',lt_of_le_of_lt (by norm_num) hG'⟩
  rcases first_or_far hp row hd hj' hv hn with h|⟨hs',hj'',_,hk'⟩
  · exact Or.inl (passes hh hg ((first_exact i j k).mp h)).2.2.1.2
  have hw : (k:ℝ) ≤ 17 := by exact_mod_cast (show k ≤ 17 by omega)
  have hv' := hh.vCell.2
  unfold floorV at hv'
  exact Or.inr ⟨le_of_not_gt fun h => not_lt.mpr hs' (h₆.mpr h),
    le_trans (by norm_num) (scale 214 hj''),by linarith only [hv',hw]⟩

theorem actual_geometry (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41) (hz : Zone r a) :
    let f := R (p.fit T)
    ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧ NearConclusion f a L ∧
      FirstDeparture f a L q ∧ Reach T f a q ∧
      JumpOrRisk T f a q (T (a+q)) ∧ (∀ u, Candidate T f a q u → JumpOrRisk T f a q u) := by
  obtain ⟨L,q,hq,hq',hu,hr,hd⟩ := Calc.exit_verified ht hk hp hi ha
  have hk' : p.k^2=0.04 := by rw [hk];norm_num
  have ho := candidate_reach ht hk' hi hu hr hd
  have h (u : ℝ) := jump_or_risk (u:=u) ht hp hk hi ha hz ho hq (hq'.trans_le hu)
  exact ⟨L,q,hq,hq',hu,hr,hd,ho,h _ (actual_candidate ht hk' hi hr hd),h⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved

open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force
end
end
