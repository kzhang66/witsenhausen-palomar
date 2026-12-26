/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP52Price
public import WitsBenchmark.BWCP52Span5
public import WitsBenchmark.BWCP52Span7
public import WitsBenchmark.BWCP52Span10

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.BackProof.EarlyWindow
set_option maxHeartbeats 15000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {s i j k a A b x h t f X H u : ℕ} {m L β ξ c y w : ℝ}

def Ahead (i j : ℕ) : Prop :=
  j+4 ≤ i ∧ 620 ≤ spanGap i j ∧ j+513 ≤ spanGap i j

def Patch (a A b x h : ℕ) : Prop :=
  ∀ {p : Parameters} {s i j k : ℕ} {y w : ℝ}, p.σ=5 → a ≤ s → s ≤ A → x ≤ j → j ≤ h →
    j < i → Necessary p false s i j k ((width b:ℝ)/40) (span s b) ((b:ℝ)/40) (shift b)
      (pad b) y w → Ahead i j

theorem link (hw : Calc.BackProof.Window a A b X H t) (hb : Calc.BackProof.Branch a x b t h (x+1) u)
    (h₀ : 101 ≤ x) (h₁ : X ≤ x) (h₂ : h ≤ H)
    (h₃ : h+3 ≤ u) (h₄ : h + max 620 (h+513) < 5*(u+1)) : Patch a A b x h := by
  intro p s i j k y w hp hs hS hj hJ hi hn
  by_cases hl : u < i
  · unfold Ahead spanGap
    omega
  obtain ⟨M,N,hb'⟩ := hw s hs hS j (h₁.trans hj) (hJ.trans h₂)
  obtain ⟨l,v,z,d,g,hl',hli,hiv,he⟩ := hb i (by omega) (by omega)
  exact False.elim ((not_le_of_gt (price hp hb' hn))
    (lower hp hs hj (h₀.trans hj) hl' hli hiv hJ he hn))

theorem attach (hf : Patch a A b x f) (hg : Patch a A b (f+1) h) : Patch a A b x h := by
  intro p s i j k y w hp hs hS hj hJ hi hn
  rcases le_or_gt j f with hh|hh
  · exact hf hp hs hS hj hh hi hn
  exact hg hp hs hS hh hJ hi hn

private theorem getspanStart0_101 : Patch 0 4 5 101 110 :=
  link wBackStart0 spanStart0_101 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanBase0_111 : Patch 0 4 5 111 120 :=
  link wBackBase0 spanBase0_111 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanBase1_121 : Patch 0 4 5 121 140 :=
  link wBackBase1 spanBase1_121 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanBase2_141 : Patch 0 4 5 141 158 :=
  link wBackBase2 spanBase2_141 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanBase2_159 : Patch 0 4 5 159 165 :=
  link wBackBase2 spanBase2_159 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanBase3_166 : Patch 0 4 5 166 178 :=
  link wBackBase3 spanBase3_166 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanBase3_179 : Patch 0 4 5 179 180 :=
  link wBackBase3 spanBase3_179 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanBase4_181 : Patch 0 4 5 181 181 :=
  link wBackBase4 spanBase4_181 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem patch5_0 : Patch 0 4 5 101 181 :=
  (attach (attach (attach getspanStart0_101 getspanBase0_111) (attach getspanBase1_121 getspanBase2_141)) (attach (attach getspanBase2_159 getspanBase3_166) (attach getspanBase3_179 getspanBase4_181)))
private theorem getspanII0_101 : Patch 0 6 7 101 107 :=
  link wBackII0 spanII0_101 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanII1_108 : Patch 0 6 7 108 119 :=
  link wBackII1 spanII1_108 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanII2_120 : Patch 0 6 7 120 134 :=
  link wBackII2 spanII2_120 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanII3_135 : Patch 0 6 7 135 155 :=
  link wBackII3 spanII3_135 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanII3_156 : Patch 0 6 7 156 159 :=
  link wBackII3 spanII3_156 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanII4_160 : Patch 0 6 7 160 171 :=
  link wBackII4 spanII4_160 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanII4_172 : Patch 0 6 7 172 174 :=
  link wBackII4 spanII4_172 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanII5_175 : Patch 0 6 7 175 179 :=
  link wBackII5 spanII5_175 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanII5_180 : Patch 0 6 7 180 181 :=
  link wBackII5 spanII5_180 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem patch7_0 : Patch 0 6 7 101 181 :=
  (attach (attach (attach getspanII0_101 getspanII1_108) (attach getspanII2_120 getspanII3_135)) (attach (attach getspanII3_156 getspanII4_160) (attach getspanII4_172 (attach getspanII5_175 getspanII5_180))))
private theorem getspanIII0_101 : Patch 0 11 10 101 115 :=
  link wBackIII0 spanIII0_101 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanIII1_116 : Patch 0 11 10 116 138 :=
  link wBackIII1 spanIII1_116 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanIII1_139 : Patch 0 11 10 139 140 :=
  link wBackIII1 spanIII1_139 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanIII2_141 : Patch 0 11 10 141 165 :=
  link wBackIII2 spanIII2_141 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanIII3_166 : Patch 0 11 10 166 179 :=
  link wBackIII3 spanIII3_166 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanIII3_180 : Patch 0 11 10 180 180 :=
  link wBackIII3 spanIII3_180 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanIII4_181 : Patch 0 11 10 181 181 :=
  link wBackIII4 spanIII4_181 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem patch10_0 : Patch 0 11 10 101 181 :=
  (attach (attach getspanIII0_101 (attach getspanIII1_116 getspanIII1_139)) (attach (attach getspanIII2_141 getspanIII3_166) (attach getspanIII3_180 getspanIII4_181)))
private theorem getspanNext0_101 : Patch 5 6 5 101 104 :=
  link wBackNext0 spanNext0_101 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanNext1_105 : Patch 5 6 5 105 111 :=
  link wBackNext1 spanNext1_105 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanNext2_112 : Patch 5 6 5 112 118 :=
  link wBackNext2 spanNext2_112 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanNext3_119 : Patch 5 6 5 119 123 :=
  link wBackNext3 spanNext3_119 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanNext4_124 : Patch 5 6 5 124 133 :=
  link wBackNext4 spanNext4_124 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanNext5_134 : Patch 5 6 5 134 155 :=
  link wBackNext5 spanNext5_134 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanNext5_156 : Patch 5 6 5 156 158 :=
  link wBackNext5 spanNext5_156 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanNext6_159 : Patch 5 6 5 159 173 :=
  link wBackNext6 spanNext6_159 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanNext7_174 : Patch 5 6 5 174 179 :=
  link wBackNext7 spanNext7_174 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem patch5_5 : Patch 5 6 5 101 179 :=
  (attach (attach (attach getspanNext0_101 getspanNext1_105) (attach getspanNext2_112 getspanNext3_119)) (attach (attach getspanNext4_124 getspanNext5_134) (attach getspanNext5_156 (attach getspanNext6_159 getspanNext7_174))))
private theorem getspanBandA0_101 : Patch 7 15 5 101 107 :=
  link wBackBandA0 spanBandA0_101 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanBandA1_108 : Patch 7 15 5 108 114 :=
  link wBackBandA1 spanBandA1_108 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanBandA2_115 : Patch 7 15 5 115 119 :=
  link wBackBandA2 spanBandA2_115 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanBandA3_120 : Patch 7 15 5 120 126 :=
  link wBackBandA3 spanBandA3_120 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanBandA4_127 : Patch 7 15 5 127 141 :=
  link wBackBandA4 spanBandA4_127 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanBandA5_142 : Patch 7 15 5 142 166 :=
  link wBackBandA5 spanBandA5_142 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanBandA6_167 : Patch 7 15 5 167 178 :=
  link wBackBandA6 spanBandA6_167 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem patch5_7 : Patch 7 15 5 101 178 :=
  (attach (attach getspanBandA0_101 (attach getspanBandA1_108 getspanBandA2_115)) (attach (attach getspanBandA3_120 getspanBandA4_127) (attach getspanBandA5_142 getspanBandA6_167)))
private theorem getspanIIb0_101 : Patch 7 39 7 101 110 :=
  link wBackIIb0 spanIIb0_101 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanIIb1_111 : Patch 7 39 7 111 117 :=
  link wBackIIb1 spanIIb1_111 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanIIb2_118 : Patch 7 39 7 118 132 :=
  link wBackIIb2 spanIIb2_118 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanIIb3_133 : Patch 7 39 7 133 162 :=
  link wBackIIb3 spanIIb3_133 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanIIb4_163 : Patch 7 39 7 163 181 :=
  link wBackIIb4 spanIIb4_163 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem patch7_7 : Patch 7 39 7 101 181 :=
  (attach (attach getspanIIb0_101 getspanIIb1_111) (attach getspanIIb2_118 (attach getspanIIb3_133 getspanIIb4_163)))
private theorem getspanIIIb0_101 : Patch 12 39 10 101 130 :=
  link wBackIIIb0 spanIIIb0_101 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanIIIb1_131 : Patch 12 39 10 131 170 :=
  link wBackIIIb1 spanIIIb1_131 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanIIIb2_171 : Patch 12 39 10 171 181 :=
  link wBackIIIb2 spanIIIb2_171 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem patch10_12 : Patch 12 39 10 101 181 :=
  (attach getspanIIIb0_101 (attach getspanIIIb1_131 getspanIIIb2_171))
private theorem getspanBandB0_101 : Patch 16 39 5 101 115 :=
  link wBackBandB0 spanBandB0_101 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanBandB1_116 : Patch 16 39 5 116 140 :=
  link wBackBandB1 spanBandB1_116 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanBandB2_141 : Patch 16 39 5 141 170 :=
  link wBackBandB2 spanBandB2_141 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanBandB3_171 : Patch 16 39 5 171 180 :=
  link wBackBandB3 spanBandB3_171 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem getspanBandB4_181 : Patch 16 39 5 181 181 :=
  link wBackBandB4 spanBandB4_181 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem patch5_16 : Patch 16 39 5 101 181 :=
  (attach (attach getspanBandB0_101 getspanBandB1_116) (attach getspanBandB2_141 (attach getspanBandB3_171 getspanBandB4_181)))

theorem ahead (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : s < 40)
    (hj : 101 ≤ j) (hn : Necessary p false s i j k m L β ξ c y w) :
    j+4 ≤ i ∧ 620 ≤ spanGap i j ∧ j+513 ≤ spanGap i j := by
  have hd := universal_rows hp (by omega) hr hn
  obtain ⟨hJ,he,ha,_⟩ := row_edges hp (by omega) hr hn
  specialize hJ hs
  change Ahead i j
  cases hr with
  | short _ =>
    have hc : Necessary p false s i j k ((width 5:ℝ)/40) (span s 5)
        ((5:ℝ)/40) (shift 5) (pad 5) y w := by
      norm_num [width,span,shift,pad] at hn ⊢
      exact hn
    by_cases h4 : s ≤ 4
    · exact patch5_0 hp (by omega) h4 hj (by omega) hd hc
    by_cases h6 : s ≤ 6
    · exact patch5_5 hp (by omega) h6 hj (by omega) hd hc
    by_cases h15 : s ≤ 15
    · exact patch5_7 hp (by omega) h15 hj (by omega) hd hc
    by_cases h39 : s ≤ 39
    · exact patch5_16 hp (by omega) h39 hj (by omega) hd hc
    omega
  | medium _ =>
    have hc : Necessary p false s i j k ((width 7:ℝ)/40) (span s 7)
        ((7:ℝ)/40) (shift 7) (pad 7) y w := by
      norm_num [width,span,shift,pad] at hn ⊢
      exact hn
    by_cases h6 : s ≤ 6
    · exact patch7_0 hp (by omega) h6 hj (by omega) hd hc
    by_cases h39 : s ≤ 39
    · exact patch7_7 hp (by omega) h39 hj (by omega) hd hc
    omega
  | long _ =>
    have hc : Necessary p false s i j k ((width 10:ℝ)/40) (span s 10)
        ((10:ℝ)/40) (shift 10) (pad 10) y w := by
      norm_num [width,span,shift,pad] at hn ⊢
      exact hn
    by_cases h11 : s ≤ 11
    · exact patch10_0 hp (by omega) h11 hj (by omega) hd hc
    by_cases h39 : s ≤ 39
    · exact patch10_12 hp (by omega) h39 hj (by omega) hd hc
    omega

  | middle _ _ => omega
  | late _ => omega

theorem early_limits (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : s < 40)
    (hk : 27 ≤ k) (hn : Necessary p false s i j k m L β ξ c y w) :
    101 ≤ j ∧ j ≤ 181 ∧ j+4 ≤ i ∧ i ≤ j+165 ∧
    620 ≤ spanGap i j ∧ j+513 ≤ spanGap i j ∧ k ≤ 95 ∧ (171 ≤ j → k ≤ 83) := by
  have hj := CP50Entry.bound hp hr hk hn
  have hJ := (row_edges hp (by omega) hr hn).1 hs
  obtain ⟨hi,hg,hg'⟩ := ahead hp hr hs hj hn
  obtain ⟨hc,hK,hk'⟩ := early_price hp hr hs hn
  have hu : i ≤ j+165 := by
    by_contra! hh
    have h : 166 ≤ i-j := by omega
    have := Nat.mul_le_mul h h
    omega
  exact ⟨hj,hJ,hi,hu,hg,hg',hK,fun h => (hk' h).2⟩
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
