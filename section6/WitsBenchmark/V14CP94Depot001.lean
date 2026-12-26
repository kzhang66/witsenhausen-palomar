/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP94Depot000

@[expose] public section

/- V14NewRapidFloorChecks -/
section

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open GateCount
set_option maxHeartbeats 350000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z a b h : ℕ} {m L β ξ c y v : ℝ} {next : Bool}

theorem strip66_101 : Cleared 29 101 103 79 := by decide +kernel
theorem strip66_104 : Cleared 29 104 114 79 := by decide +kernel
theorem strip66_115 : Cleared 29 115 134 79 := by decide +kernel
theorem strip66_135 : Cleared 29 135 160 79 := by decide +kernel
theorem strip66_161 : Cleared 29 161 188 79 := by decide +kernel
theorem strip66_189 : Cleared 29 189 225 79 := by decide +kernel
theorem strip80_101 : Cleared 32 101 103 84 := by decide +kernel
theorem strip80_104 : Cleared 32 104 116 84 := by decide +kernel
theorem strip80_117 : Cleared 32 117 139 84 := by decide +kernel
theorem strip80_140 : Cleared 32 140 167 84 := by decide +kernel
theorem strip80_168 : Cleared 32 168 194 84 := by decide +kernel
theorem strip80_195 : Cleared 32 195 226 84 := by decide +kernel
theorem strip85_101 : Cleared 33 101 105 85 := by decide +kernel
theorem strip85_106 : Cleared 33 106 122 85 := by decide +kernel
theorem strip85_123 : Cleared 33 123 148 85 := by decide +kernel
theorem strip85_149 : Cleared 33 149 177 85 := by decide +kernel
theorem strip85_178 : Cleared 33 178 205 85 := by decide +kernel
theorem strip85_206 : Cleared 33 206 251 85 := by decide +kernel
theorem strip86_101 : Cleared 34 101 104 87 := by decide +kernel
theorem strip86_105 : Cleared 34 105 119 87 := by decide +kernel
theorem strip86_120 : Cleared 34 120 145 87 := by decide +kernel
theorem strip86_146 : Cleared 34 146 174 87 := by decide +kernel
theorem strip86_175 : Cleared 34 175 201 87 := by decide +kernel
theorem strip86_202 : Cleared 34 202 232 87 := by decide +kernel
theorem strip88_101 : Cleared 35 101 103 89 := by decide +kernel
theorem strip88_104 : Cleared 35 104 118 89 := by decide +kernel
theorem strip88_119 : Cleared 35 119 144 89 := by decide +kernel
theorem strip88_145 : Cleared 35 145 173 89 := by decide +kernel
theorem strip88_174 : Cleared 35 174 198 89 := by decide +kernel
theorem strip88_199 : Cleared 35 199 226 89 := by decide +kernel
theorem strip90_101 : Cleared 37 101 104 91 := by decide +kernel
theorem strip90_105 : Cleared 37 105 122 91 := by decide +kernel
theorem strip90_123 : Cleared 37 123 151 91 := by decide +kernel
theorem strip90_152 : Cleared 37 152 181 91 := by decide +kernel
theorem strip90_182 : Cleared 37 182 206 91 := by decide +kernel
theorem strip90_207 : Cleared 37 207 235 91 := by decide +kernel
theorem strip92_101 : Cleared 39 101 103 93 := by decide +kernel
theorem strip92_104 : Cleared 39 104 122 93 := by decide +kernel
theorem strip92_123 : Cleared 39 123 153 93 := by decide +kernel
theorem strip92_154 : Cleared 39 154 184 93 := by decide +kernel
theorem strip92_185 : Cleared 39 185 210 93 := by decide +kernel
theorem strip92_211 : Cleared 39 211 238 93 := by decide +kernel
theorem strip94_101 : Cleared 41 101 103 94 := by decide +kernel
theorem strip94_104 : Cleared 41 104 124 94 := by decide +kernel
theorem strip94_125 : Cleared 41 125 158 94 := by decide +kernel
theorem strip94_159 : Cleared 41 159 190 94 := by decide +kernel
theorem strip94_191 : Cleared 41 191 215 94 := by decide +kernel
theorem strip94_216 : Cleared 41 216 246 94 := by decide +kernel
theorem strip95_101 : Cleared 42 101 104 95 := by decide +kernel
theorem strip95_105 : Cleared 42 105 127 95 := by decide +kernel
theorem strip95_128 : Cleared 42 128 163 95 := by decide +kernel
theorem strip95_164 : Cleared 42 164 194 95 := by decide +kernel
theorem strip95_195 : Cleared 42 195 219 95 := by decide +kernel
theorem strip95_220 : Cleared 42 220 255 95 := by decide +kernel
theorem strip96_101 : Cleared 44 101 103 96 := by decide +kernel
theorem strip96_104 : Cleared 44 104 127 96 := by decide +kernel
theorem strip96_128 : Cleared 44 128 165 96 := by decide +kernel
theorem strip96_166 : Cleared 44 166 198 96 := by decide +kernel
theorem strip96_199 : Cleared 44 199 225 96 := by decide +kernel
theorem strip96_226 : Cleared 44 226 267 96 := by decide +kernel
theorem strip97_101 : Cleared 50 101 103 99 := by decide +kernel
theorem strip97_104 : Cleared 50 104 134 99 := by decide +kernel
theorem strip97_135 : Cleared 50 135 178 99 := by decide +kernel
theorem strip97_179 : Cleared 50 179 212 99 := by decide +kernel
theorem strip97_213 : Cleared 50 213 240 99 := by decide +kernel
theorem strip100_101 : Cleared 58 101 103 100 := by decide +kernel
theorem strip100_104 : Cleared 58 104 144 100 := by decide +kernel
theorem strip100_145 : Cleared 58 145 195 100 := by decide +kernel
theorem strip100_196 : Cleared 58 196 232 100 := by decide +kernel
theorem strip100_233 : Cleared 58 233 281 100 := by decide +kernel

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end

/- V14NewRapidFloor -/
section

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open GateCount
set_option maxHeartbeats 350000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z a b h : ℕ} {m L β ξ c y v : ℝ} {next : Bool}


private theorem p94_10_terminal (hn : Necessary p next s i j k m L β ξ c y v)
    (hi : a ≤ i) (hj : j ≤ h) (he : 8800+(h+1)^2 ≤ (a-h)^2) : False := by
  have hr := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have h₀ := risk_max s j
  have h₁ := Nat.pow_le_pow_left (show a-h ≤ base i j by unfold base;omega) 2
  have h₂ := Nat.pow_le_pow_left (Nat.add_le_add_right hj 1) 2
  simp only [pow_two] at he h₁ h₂
  omega

private theorem p94_10_middle_range (hs : 40 ≤ s) (hc : RowCode s m L β ξ c) :
    β ≤ 0.20 ∧ (76:ℝ)/40 ≤ m ∧ 0 < m := by
  cases hc <;> first | omega | norm_num

private theorem p94_10_late_range (hs : 60 ≤ s) (hc : RowCode s m L β ξ c) :
    β ≤ 0.20 ∧ (100:ℝ)/40 ≤ m ∧ 0 < m := by
  cases hc <;> first | omega | norm_num

theorem away66 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 40 ≤ s) (hj : 66 ≤ j) (hh : j ≤ 79) :
    ¬ Necessary p next s i j k m L β ξ c y v := by
  intro hn
  have hi := hn.indices.2.1
  obtain ⟨ha,hw,hm⟩ := p94_10_middle_range (by omega) hc
  have hM : Sharp.trialM 29 ≤ floorProb p s j m :=
    (Lift.mass (s:=40) (j:=66) (w:=76) (q:=28) (n:=1) hp (by decide) hw
      (by decide +kernel)).trans (north hp hs hj hm)
  by_cases hu : i ≤ 103
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip66_101 hn
  by_cases hu : i ≤ 114
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip66_104 hn
  by_cases hu : i ≤ 134
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip66_115 hn
  by_cases hu : i ≤ 160
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip66_135 hn
  by_cases hu : i ≤ 188
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip66_161 hn
  by_cases hu : i ≤ 225
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip66_189 hn
  exact p94_10_terminal (a:=226) hn (by omega) hh (by decide)

theorem away80 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 40 ≤ s) (hj : 80 ≤ j) (hh : j ≤ 84) :
    ¬ Necessary p next s i j k m L β ξ c y v := by
  intro hn
  have hi := hn.indices.2.1
  obtain ⟨ha,hw,hm⟩ := p94_10_middle_range (by omega) hc
  have hM : Sharp.trialM 32 ≤ floorProb p s j m :=
    (Lift.mass (s:=40) (j:=80) (w:=76) (q:=31) (n:=1) hp (by decide) hw
      (by decide +kernel)).trans (north hp hs hj hm)
  by_cases hu : i ≤ 103
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip80_101 hn
  by_cases hu : i ≤ 116
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip80_104 hn
  by_cases hu : i ≤ 139
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip80_117 hn
  by_cases hu : i ≤ 167
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip80_140 hn
  by_cases hu : i ≤ 194
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip80_168 hn
  by_cases hu : i ≤ 226
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip80_195 hn
  exact p94_10_terminal (a:=227) hn (by omega) hh (by decide)

theorem away85 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 40 ≤ s) (hj : 85 ≤ j) (hh : j ≤ 85) :
    ¬ Necessary p next s i j k m L β ξ c y v := by
  intro hn
  have hi := hn.indices.2.1
  obtain ⟨ha,hw,hm⟩ := p94_10_middle_range (by omega) hc
  have hM : Sharp.trialM 33 ≤ floorProb p s j m :=
    (Lift.mass (s:=40) (j:=85) (w:=76) (q:=32) (n:=1) hp (by decide) hw
      (by decide +kernel)).trans (north hp hs hj hm)
  by_cases hu : i ≤ 105
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip85_101 hn
  by_cases hu : i ≤ 122
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip85_106 hn
  by_cases hu : i ≤ 148
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip85_123 hn
  by_cases hu : i ≤ 177
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip85_149 hn
  by_cases hu : i ≤ 205
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip85_178 hn
  by_cases hu : i ≤ 251
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip85_206 hn
  exact p94_10_terminal (a:=252) hn (by omega) hh (by decide)

theorem away86 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 41 ≤ s) (hj : 86 ≤ j) (hh : j ≤ 87) :
    ¬ Necessary p next s i j k m L β ξ c y v := by
  intro hn
  have hi := hn.indices.2.1
  obtain ⟨ha,hw,hm⟩ := p94_10_middle_range (by omega) hc
  have hM : Sharp.trialM 34 ≤ floorProb p s j m :=
    (Lift.mass (s:=41) (j:=86) (w:=76) (q:=33) (n:=1) hp (by decide) hw
      (by decide +kernel)).trans (north hp hs hj hm)
  by_cases hu : i ≤ 104
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip86_101 hn
  by_cases hu : i ≤ 119
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip86_105 hn
  by_cases hu : i ≤ 145
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip86_120 hn
  by_cases hu : i ≤ 174
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip86_146 hn
  by_cases hu : i ≤ 201
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip86_175 hn
  by_cases hu : i ≤ 232
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip86_202 hn
  exact p94_10_terminal (a:=233) hn (by omega) hh (by decide)

theorem away88 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 42 ≤ s) (hj : 88 ≤ j) (hh : j ≤ 89) :
    ¬ Necessary p next s i j k m L β ξ c y v := by
  intro hn
  have hi := hn.indices.2.1
  obtain ⟨ha,hw,hm⟩ := p94_10_middle_range (by omega) hc
  have hM : Sharp.trialM 35 ≤ floorProb p s j m :=
    (Lift.mass (s:=42) (j:=88) (w:=76) (q:=33) (n:=2) hp (by decide) hw
      (by decide +kernel)).trans (north hp hs hj hm)
  by_cases hu : i ≤ 103
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip88_101 hn
  by_cases hu : i ≤ 118
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip88_104 hn
  by_cases hu : i ≤ 144
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip88_119 hn
  by_cases hu : i ≤ 173
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip88_145 hn
  by_cases hu : i ≤ 198
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip88_174 hn
  by_cases hu : i ≤ 226
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip88_199 hn
  exact p94_10_terminal (a:=227) hn (by omega) hh (by decide)

theorem away90 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 46 ≤ s) (hj : 90 ≤ j) (hh : j ≤ 91) :
    ¬ Necessary p next s i j k m L β ξ c y v := by
  intro hn
  have hi := hn.indices.2.1
  obtain ⟨ha,hw,hm⟩ := p94_10_middle_range (by omega) hc
  have hM : Sharp.trialM 37 ≤ floorProb p s j m :=
    (Lift.mass (s:=46) (j:=90) (w:=76) (q:=35) (n:=2) hp (by decide) hw
      (by decide +kernel)).trans (north hp hs hj hm)
  by_cases hu : i ≤ 104
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip90_101 hn
  by_cases hu : i ≤ 122
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip90_105 hn
  by_cases hu : i ≤ 151
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip90_123 hn
  by_cases hu : i ≤ 181
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip90_152 hn
  by_cases hu : i ≤ 206
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip90_182 hn
  by_cases hu : i ≤ 235
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip90_207 hn
  exact p94_10_terminal (a:=236) hn (by omega) hh (by decide)

theorem away92 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 50 ≤ s) (hj : 92 ≤ j) (hh : j ≤ 93) :
    ¬ Necessary p next s i j k m L β ξ c y v := by
  intro hn
  have hi := hn.indices.2.1
  obtain ⟨ha,hw,hm⟩ := p94_10_middle_range (by omega) hc
  have hM : Sharp.trialM 39 ≤ floorProb p s j m :=
    (Lift.mass (s:=50) (j:=92) (w:=76) (q:=38) (n:=1) hp (by decide) hw
      (by decide +kernel)).trans (north hp hs hj hm)
  by_cases hu : i ≤ 103
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip92_101 hn
  by_cases hu : i ≤ 122
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip92_104 hn
  by_cases hu : i ≤ 153
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip92_123 hn
  by_cases hu : i ≤ 184
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip92_154 hn
  by_cases hu : i ≤ 210
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip92_185 hn
  by_cases hu : i ≤ 238
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip92_211 hn
  exact p94_10_terminal (a:=239) hn (by omega) hh (by decide)

theorem away94 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 53 ≤ s) (hj : 94 ≤ j) (hh : j ≤ 94) :
    ¬ Necessary p next s i j k m L β ξ c y v := by
  intro hn
  have hi := hn.indices.2.1
  obtain ⟨ha,hw,hm⟩ := p94_10_middle_range (by omega) hc
  have hM : Sharp.trialM 41 ≤ floorProb p s j m :=
    (Lift.mass (s:=53) (j:=94) (w:=76) (q:=39) (n:=2) hp (by decide) hw
      (by decide +kernel)).trans (north hp hs hj hm)
  by_cases hu : i ≤ 103
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip94_101 hn
  by_cases hu : i ≤ 124
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip94_104 hn
  by_cases hu : i ≤ 158
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip94_125 hn
  by_cases hu : i ≤ 190
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip94_159 hn
  by_cases hu : i ≤ 215
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip94_191 hn
  by_cases hu : i ≤ 246
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip94_216 hn
  exact p94_10_terminal (a:=247) hn (by omega) hh (by decide)

theorem away95 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 55 ≤ s) (hj : 95 ≤ j) (hh : j ≤ 95) :
    ¬ Necessary p next s i j k m L β ξ c y v := by
  intro hn
  have hi := hn.indices.2.1
  obtain ⟨ha,hw,hm⟩ := p94_10_middle_range (by omega) hc
  have hM : Sharp.trialM 42 ≤ floorProb p s j m :=
    (Lift.mass (s:=55) (j:=95) (w:=76) (q:=41) (n:=1) hp (by decide) hw
      (by decide +kernel)).trans (north hp hs hj hm)
  by_cases hu : i ≤ 104
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip95_101 hn
  by_cases hu : i ≤ 127
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip95_105 hn
  by_cases hu : i ≤ 163
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip95_128 hn
  by_cases hu : i ≤ 194
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip95_164 hn
  by_cases hu : i ≤ 219
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip95_195 hn
  by_cases hu : i ≤ 255
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip95_220 hn
  exact p94_10_terminal (a:=256) hn (by omega) hh (by decide)

theorem away96 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 59 ≤ s) (hj : 96 ≤ j) (hh : j ≤ 96) :
    ¬ Necessary p next s i j k m L β ξ c y v := by
  intro hn
  have hi := hn.indices.2.1
  obtain ⟨ha,hw,hm⟩ := p94_10_middle_range (by omega) hc
  have hM : Sharp.trialM 44 ≤ floorProb p s j m :=
    (Lift.mass (s:=59) (j:=96) (w:=76) (q:=43) (n:=1) hp (by decide) hw
      (by decide +kernel)).trans (north hp hs hj hm)
  by_cases hu : i ≤ 103
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip96_101 hn
  by_cases hu : i ≤ 127
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip96_104 hn
  by_cases hu : i ≤ 165
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip96_128 hn
  by_cases hu : i ≤ 198
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip96_166 hn
  by_cases hu : i ≤ 225
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip96_199 hn
  by_cases hu : i ≤ 267
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip96_226 hn
  exact p94_10_terminal (a:=268) hn (by omega) hh (by decide)

theorem away97 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hj : 97 ≤ j) (hh : j ≤ 99) :
    ¬ Necessary p next s i j k m L β ξ c y v := by
  intro hn
  have hi := hn.indices.2.1
  obtain ⟨ha,hw,hm⟩ := p94_10_late_range (by omega) hc
  have hM : Sharp.trialM 50 ≤ floorProb p s j m :=
    (Lift.mass (s:=60) (j:=97) (w:=100) (q:=49) (n:=1) hp (by decide) hw
      (by decide +kernel)).trans (north hp hs hj hm)
  by_cases hu : i ≤ 103
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip97_101 hn
  by_cases hu : i ≤ 134
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip97_104 hn
  by_cases hu : i ≤ 178
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip97_135 hn
  by_cases hu : i ≤ 212
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip97_179 hn
  by_cases hu : i ≤ 240
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip97_213 hn
  exact p94_10_terminal (a:=241) hn (by omega) hh (by decide)

theorem away100 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 74 ≤ s) (hj : 100 ≤ j) (hh : j ≤ 100) :
    ¬ Necessary p next s i j k m L β ξ c y v := by
  intro hn
  have hi := hn.indices.2.1
  obtain ⟨ha,hw,hm⟩ := p94_10_late_range (by omega) hc
  have hM : Sharp.trialM 58 ≤ floorProb p s j m :=
    (Lift.mass (s:=74) (j:=100) (w:=100) (q:=57) (n:=1) hp (by decide) hw
      (by decide +kernel)).trans (north hp hs hj hm)
  by_cases hu : i ≤ 103
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip100_101 hn
  by_cases hu : i ≤ 144
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip100_104 hn
  by_cases hu : i ≤ 195
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip100_145 hn
  by_cases hu : i ≤ 232
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip100_196 hn
  by_cases hu : i ≤ 281
  · exact clear_block hc ha hM (by decide) (by decide) (by omega) hu hh strip100_233 hn
  exact p94_10_terminal (a:=282) hn (by omega) hh (by decide)

/-- Strict new lower endpoint for an unexcluded jump index. -/
def startJ (s : ℕ) :=
  if s < 41 then 86 else
  if s < 42 then 88 else
  if s < 46 then 90 else
  if s < 50 then 92 else
  if s < 53 then 94 else
  if s < 55 then 95 else
  if s < 59 then 96 else
  if s < 60 then 97 else
  if s < 74 then 100 else
  101

theorem at_least_startJ (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 40 ≤ s) (hj : 66 ≤ j) (hn : Necessary p next s i j k m L β ξ c y v) :
    startJ s ≤ j := by
  by_cases hj79 : j ≤ 79
  · exact (away66 hp hc (by omega) (by omega) hj79 hn).elim
  by_cases hj84 : j ≤ 84
  · exact (away80 hp hc (by omega) (by omega) hj84 hn).elim
  by_cases hj85 : j ≤ 85
  · exact (away85 hp hc (by omega) (by omega) hj85 hn).elim
  by_cases hs41 : s < 41
  · unfold startJ; split_ifs; omega
  by_cases hj87 : j ≤ 87
  · exact (away86 hp hc (by omega) (by omega) hj87 hn).elim
  by_cases hs42 : s < 42
  · unfold startJ; split_ifs; omega
  by_cases hj89 : j ≤ 89
  · exact (away88 hp hc (by omega) (by omega) hj89 hn).elim
  by_cases hs46 : s < 46
  · unfold startJ; split_ifs; omega
  by_cases hj91 : j ≤ 91
  · exact (away90 hp hc (by omega) (by omega) hj91 hn).elim
  by_cases hs50 : s < 50
  · unfold startJ; split_ifs; omega
  by_cases hj93 : j ≤ 93
  · exact (away92 hp hc (by omega) (by omega) hj93 hn).elim
  by_cases hs53 : s < 53
  · unfold startJ; split_ifs; omega
  by_cases hj94 : j ≤ 94
  · exact (away94 hp hc (by omega) (by omega) hj94 hn).elim
  by_cases hs55 : s < 55
  · unfold startJ; split_ifs; omega
  by_cases hj95 : j ≤ 95
  · exact (away95 hp hc (by omega) (by omega) hj95 hn).elim
  by_cases hs59 : s < 59
  · unfold startJ; split_ifs; omega
  by_cases hj96 : j ≤ 96
  · exact (away96 hp hc (by omega) (by omega) hj96 hn).elim
  by_cases hs60 : s < 60
  · unfold startJ; split_ifs; omega
  by_cases hj99 : j ≤ 99
  · exact (away97 hp hc (by omega) (by omega) hj99 hn).elim
  by_cases hs74 : s < 74
  · unfold startJ; split_ifs; omega
  by_cases hj100 : j ≤ 100
  · exact (away100 hp hc (by omega) (by omega) hj100 hn).elim
  unfold startJ; split_ifs; omega

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end

/- V14NewRapidShort -/
section

noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open GateCount
set_option maxHeartbeats 15000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {p : Parameters} {s i j k z h a : ℕ} {m L β ξ c y v : ℝ} {next : Bool}

/-- For q₊ ≤ 3 the paper permits the sharper slope 0.18. The price
uses individual 0.01 observation cells in this most sensitive range. -/
def narrowSpan (i h : ℕ) := 50*i-9*(h+1)
def narrowRisk (z i h : ℕ) := (narrowSpan i h)^2*score z i/(40000*unit)

theorem narrow_lower (hi : 101 ≤ i) (hj : j ≤ h) (hu : h ≤ 119) :
    floorV (narrowRisk z i h) ≤ (gapFloor i j)^2 * val (score z i) := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr
    (Nat.div_mul_le_self ((narrowSpan i h)^2 * score z i) (40000*unit))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] at hh
  have hs : (narrowSpan i h:ℝ)/2000 ≤ gapFloor i j := by
    have hu' : (h:ℝ) ≤ 119 := by exact_mod_cast hu
    have hj' := Nat.cast_le (α:=ℝ) |>.mpr hj
    unfold narrowSpan gapFloor slopeEdge Saving.Near.rate node
    have h₃ : (j:ℝ)/40+0.025 ≤ 3 := by linarith only [hu',hj']
    rw [Nat.cast_sub (by omega),if_pos h₃]
    push_cast
    linarith only [hj']
  have hn := pow_le_pow_left₀ (by positivity) hs 2
  unfold floorV narrowRisk val
  rw [←mul_div_assoc,le_div_iff₀ unit_pos]
  linarith only [hh,mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) (score z i))]

theorem narrow_clear (hc : RowCode s m L β ξ c)
    (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hj : j ≤ h) (hu : h ≤ 119)
    (he : 8800+(h+1)^2 ≤ 400*narrowRisk z i h+(i-h)^2) :
    ¬ Necessary p next s i j k m L β ξ c y v := by
  intro hn
  have hi := hn.indices.2.1
  have hk : k < narrowRisk z i h := by
    have hr := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
    have h₀ := risk_max s j
    have h₁ := Nat.pow_le_pow_left (show i-h ≤ base i j by unfold base;omega) 2
    have h₂ := Nat.pow_le_pow_left (Nat.add_le_add_right hj 1) 2
    simp only [pow_two] at he h₁ h₂
    omega
  obtain ⟨_,hb,ha⟩ := row_bounds hc
  have hg := (narrow_lower (z:=z) hi hj hu).trans
    (mul_le_mul_of_nonneg_left (price (by omega) hb ha hz) (sq_nonneg _))
  have hw := (hn.pressure _ 1 _ hm (Sharp.trialM_pos hz)
    (admissible (by omega : 100 ≤ i) le_rfl hb) (by norm_num)).1
  have hs : (k:ℝ)+1 ≤ narrowRisk z i h := by exact_mod_cast (show k+1 ≤ narrowRisk z i h from hk)
  unfold floorV at hg hw
  linarith only [hg,hw,hs]

private theorem p94_11_short_tail (hn : Necessary p next s i j k m L β ξ c y v)
    (hi : a ≤ i) (hj : j ≤ h) (he : 8800+(h+1)^2 ≤ (a-h)^2) : False := by
  have hr := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have h₀ := risk_max s j
  have h₁ := Nat.pow_le_pow_left (show a-h ≤ base i j by unfold base;omega) 2
  have h₂ := Nat.pow_le_pow_left (Nat.add_le_add_right hj 1) 2
  simp only [pow_two] at he h₁ h₂
  omega

private theorem p94_11_short_row (hs : 40 ≤ s) (hc : RowCode s m L β ξ c) :
    β ≤ 0.20 ∧ (76:ℝ)/40 ≤ m ∧ 0 < m := by
  cases hc <;> first | omega | norm_num

theorem short86 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 40 ≤ s) (hj : 86 ≤ j) (hh : j ≤ 91) :
    ¬ Necessary p next s i j k m L β ξ c y v := by
  intro hn
  have hi := hn.indices.2.1
  obtain ⟨ha,hw,hm⟩ := p94_11_short_row hs hc
  have hM : Sharp.trialM 33 ≤ floorProb p s j m :=
    (Lift.mass (s:=40) (j:=86) (w:=76) (q:=32) (n:=1) hp (by decide) hw
      (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h : i = 101
  · subst i
    exact narrow_clear hc hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases hu : i ≤ 104
  · exact clear_block (l:=102) hc ha hM (by decide) (by decide) (by omega) hu hh
      (by decide +kernel) hn
  by_cases hu : i ≤ 114
  · exact clear_block (l:=105) hc ha hM (by decide) (by decide) (by omega) hu hh
      (by decide +kernel) hn
  by_cases hu : i ≤ 134
  · exact clear_block (l:=115) hc ha hM (by decide) (by decide) (by omega) hu hh
      (by decide +kernel) hn
  by_cases hu : i ≤ 159
  · exact clear_block (l:=135) hc ha hM (by decide) (by decide) (by omega) hu hh
      (by decide +kernel) hn
  by_cases hu : i ≤ 182
  · exact clear_block (l:=160) hc ha hM (by decide) (by decide) (by omega) hu hh
      (by decide +kernel) hn
  by_cases hu : i ≤ 203
  · exact clear_block (l:=183) hc ha hM (by decide) (by decide) (by omega) hu hh
      (by decide +kernel) hn
  by_cases hu : i ≤ 225
  · exact clear_block (l:=204) hc ha hM (by decide) (by decide) (by omega) hu hh
      (by decide +kernel) hn
  exact p94_11_short_tail (a:=226) hn (by omega) hh (by decide)

theorem short92 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 40 ≤ s) (hj : 92 ≤ j) (hh : j ≤ 92) :
    ¬ Necessary p next s i j k m L β ξ c y v := by
  intro hn
  have hi := hn.indices.2.1
  obtain ⟨ha,hw,hm⟩ := p94_11_short_row hs hc
  have hM : Sharp.trialM 35 ≤ floorProb p s j m :=
    (Lift.mass (s:=40) (j:=92) (w:=76) (q:=33) (n:=2) hp (by decide) hw
      (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h : i = 101
  · subst i
    exact narrow_clear hc hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases hu : i ≤ 106
  · exact clear_block (l:=102) hc ha hM (by decide) (by decide) (by omega) hu hh
      (by decide +kernel) hn
  by_cases hu : i ≤ 122
  · exact clear_block (l:=107) hc ha hM (by decide) (by decide) (by omega) hu hh
      (by decide +kernel) hn
  by_cases hu : i ≤ 148
  · exact clear_block (l:=123) hc ha hM (by decide) (by decide) (by omega) hu hh
      (by decide +kernel) hn
  by_cases hu : i ≤ 175
  · exact clear_block (l:=149) hc ha hM (by decide) (by decide) (by omega) hu hh
      (by decide +kernel) hn
  by_cases hu : i ≤ 198
  · exact clear_block (l:=176) hc ha hM (by decide) (by decide) (by omega) hu hh
      (by decide +kernel) hn
  by_cases hu : i ≤ 220
  · exact clear_block (l:=199) hc ha hM (by decide) (by decide) (by omega) hu hh
      (by decide +kernel) hn
  by_cases hu : i ≤ 263
  · exact clear_block (l:=221) hc ha hM (by decide) (by decide) (by omega) hu hh
      (by decide +kernel) hn
  exact p94_11_short_tail (a:=264) hn (by omega) hh (by decide)

/-- This is the q₋ > 2.30 clause of the first pass of E.10 for s ≥ 40.
It applies for every k, without using any second-pass estimate. -/
theorem over_230 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 40 ≤ s) (hj : 66 ≤ j) (hn : Necessary p next s i j k m L β ξ c y v) :
    93 ≤ j := by
  have ha := at_least_startJ hp hc hs hj hn
  have hb : 86 ≤ j := by unfold startJ at ha;split_ifs at ha <;> omega
  by_cases hh : j ≤ 91
  · exact (short86 hp hc hs hb hh hn).elim
  by_contra! h
  exact short92 hp hc hs (by omega) (by omega) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open GateCount
set_option maxHeartbeats 300000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {p : Parameters} {s i j k z h a l u : ℕ} {m L β ξ c y v : ℝ} {next : Bool}


/-- Moving i up by 2 and β down by .05 keeps both baseP and pressGap
exactly unchanged. Thus the slab debit covers the full range of RowCode. -/
theorem whole_earnings (hl : 101 ≤ l) (hi : l ≤ i) (hu : i+2 ≤ u)
    (hb : 0.125 ≤ β) (ha : β ≤ 0.25) (hz : 0 < z) :
    val (earnings z l u) ≤ debitRows (Sharp.trialM z) β i (5*blocks l) := by
  by_cases h : β ≤ 0.20
  · exact earnings_le hl hi (by omega) hb h hz
  have h' := earnings_le hl (by omega : l ≤ i+2) hu
    (by linarith only [h] : 0.125 ≤ β-0.05) (by linarith only [ha]) hz
  have he : baseP (i+2) (β-0.05) = baseP i β := by
    unfold baseP node
    push_cast
    ring
  unfold debitRows pressGap at h' ⊢
  rw [he] at h'
  exact h'

theorem whole_clear (hc : RowCode s m L β ξ c)
    (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i+2 ≤ u) (hj : j ≤ h)
    (hr : Cleared z l u h) :
    ¬ Necessary p next s i j k m L β ξ c y v := by
  intro hn
  have hk := clearance hn hi hj hr
  obtain ⟨_,hb,ha⟩ := row_bounds hc
  have hg := (lowerRisk_le (z:=z) (u:=u) hi hj hl hn.indices.2.2.2.2.1).trans
    (mul_le_mul_of_nonneg_left (whole_earnings hl hi hu hb ha hz) (sq_nonneg _))
  have hw := (hn.pressure _ 1 _ hm (Sharp.trialM_pos hz)
    (admissible (by omega : 100 ≤ l) hi hb) (by norm_num)).1
  have hs : (k:ℝ)+1 ≤ lowerRisk z l u h := by exact_mod_cast (show k+1 ≤ lowerRisk z l u h from hk)
  unfold floorV at hg hw
  linarith only [hg,hw,hs]

private theorem p94_11_whole_tail (hn : Necessary p next s i j k m L β ξ c y v)
    (hi : a ≤ i) (hj : j ≤ h) (he : 8800+(h+1)^2 ≤ (a-h)^2) : False := by
  have hr := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have h₀ := risk_max s j
  have h₁ := Nat.pow_le_pow_left (show a-h ≤ base i j by unfold base;omega) 2
  have h₂ := Nat.pow_le_pow_left (Nat.add_le_add_right hj 1) 2
  simp only [pow_two] at he h₁ h₂
  omega

/-- Three center and incoming-width combinations, including all s ≥ 37. -/
def WideEnough (s : ℕ) (m : ℝ) :=
  37 ≤ s ∨ 26 ≤ s ∧ 2.7 ≤ m ∨ 16 ≤ s ∧ 3.65 ≤ m

private theorem p94_11_begin66 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : WideEnough s m) (hj : 66 ≤ j) (hh : j ≤ 81) :
    ¬ Necessary p next s i j k m L β ξ c y v := by
  intro hn
  have hi := hn.indices.2.1
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 28 ≤ floorProb p s j m := by
    rcases hs with hs | ⟨hs,hw⟩ | ⟨hs,hw⟩
    · exact (Lift.mass (s:=37) (j:=66) (w:=76) (q:=27) (n:=1) hp (by decide)
        (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=26) (j:=66) (w:=108) (q:=27) (n:=1) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=16) (j:=66) (w:=146) (q:=27) (n:=1) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h : i = 101
  · subst i
    exact narrow_clear hc hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases hu : i ≤ 102
  · exact whole_clear (l:=102) (u:=104) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 104
  · exact whole_clear (l:=103) (u:=106) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 110
  · exact whole_clear (l:=105) (u:=112) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 122
  · exact whole_clear (l:=111) (u:=124) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 140
  · exact whole_clear (l:=123) (u:=142) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 162
  · exact whole_clear (l:=141) (u:=164) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 185
  · exact whole_clear (l:=163) (u:=187) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 211
  · exact whole_clear (l:=186) (u:=213) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  exact p94_11_whole_tail (a:=212) hn (by omega) hh (by decide)

private theorem p94_11_begin82 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : WideEnough s m) (hj : 82 ≤ j) (hh : j ≤ 87) :
    ¬ Necessary p next s i j k m L β ξ c y v := by
  intro hn
  have hi := hn.indices.2.1
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 31 ≤ floorProb p s j m := by
    rcases hs with hs | ⟨hs,hw⟩ | ⟨hs,hw⟩
    · exact (Lift.mass (s:=37) (j:=82) (w:=76) (q:=30) (n:=1) hp (by decide)
        (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=26) (j:=82) (w:=108) (q:=30) (n:=1) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=16) (j:=82) (w:=146) (q:=30) (n:=1) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h : i = 101
  · subst i
    exact narrow_clear hc hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases hu : i ≤ 103
  · exact whole_clear (l:=102) (u:=105) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 110
  · exact whole_clear (l:=104) (u:=112) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 125
  · exact whole_clear (l:=111) (u:=127) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 146
  · exact whole_clear (l:=126) (u:=148) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 168
  · exact whole_clear (l:=147) (u:=170) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 189
  · exact whole_clear (l:=169) (u:=191) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 211
  · exact whole_clear (l:=190) (u:=213) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 254
  · exact whole_clear (l:=212) (u:=256) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  exact p94_11_whole_tail (a:=255) hn (by omega) hh (by decide)

private theorem p94_11_begin88 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : WideEnough s m) (hj : 88 ≤ j) (hh : j ≤ 91) :
    ¬ Necessary p next s i j k m L β ξ c y v := by
  intro hn
  have hi := hn.indices.2.1
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 33 ≤ floorProb p s j m := by
    rcases hs with hs | ⟨hs,hw⟩ | ⟨hs,hw⟩
    · exact (Lift.mass (s:=37) (j:=88) (w:=76) (q:=31) (n:=2) hp (by decide)
        (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=26) (j:=88) (w:=108) (q:=31) (n:=2) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=16) (j:=88) (w:=146) (q:=31) (n:=2) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h : i = 101
  · subst i
    exact narrow_clear hc hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases hu : i ≤ 102
  · exact whole_clear (l:=102) (u:=104) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 105
  · exact whole_clear (l:=103) (u:=107) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 116
  · exact whole_clear (l:=106) (u:=118) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 135
  · exact whole_clear (l:=117) (u:=137) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 158
  · exact whole_clear (l:=136) (u:=160) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 180
  · exact whole_clear (l:=159) (u:=182) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 199
  · exact whole_clear (l:=181) (u:=201) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 218
  · exact whole_clear (l:=200) (u:=220) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 258
  · exact whole_clear (l:=219) (u:=260) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  exact p94_11_whole_tail (a:=259) hn (by omega) hh (by decide)

private theorem p94_11_begin92 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : WideEnough s m) (hj : 92 ≤ j) (hh : j ≤ 92) :
    ¬ Necessary p next s i j k m L β ξ c y v := by
  intro hn
  have hi := hn.indices.2.1
  have hm : 0 < m := by cases hc <;> norm_num
  have hM : Sharp.trialM 34 ≤ floorProb p s j m := by
    rcases hs with hs | ⟨hs,hw⟩ | ⟨hs,hw⟩
    · exact (Lift.mass (s:=37) (j:=92) (w:=76) (q:=32) (n:=2) hp (by decide)
        (by cases hc <;> norm_num) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=26) (j:=92) (w:=108) (q:=32) (n:=2) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
    · exact (Lift.mass (s:=16) (j:=92) (w:=146) (q:=31) (n:=3) hp (by decide)
        (by linarith only [hw]) (by decide +kernel)).trans (north hp hs hj hm)
  by_cases h : i = 101
  · subst i
    exact narrow_clear hc hM (by decide) hh (by decide) (by decide +kernel) hn
  by_cases hu : i ≤ 102
  · exact whole_clear (l:=102) (u:=104) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 105
  · exact whole_clear (l:=103) (u:=107) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 117
  · exact whole_clear (l:=106) (u:=119) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 139
  · exact whole_clear (l:=118) (u:=141) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 164
  · exact whole_clear (l:=140) (u:=166) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 185
  · exact whole_clear (l:=165) (u:=187) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 203
  · exact whole_clear (l:=186) (u:=205) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 222
  · exact whole_clear (l:=204) (u:=224) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  by_cases hu : i ≤ 282
  · exact whole_clear (l:=223) (u:=284) hc hM (by decide) (by decide) (by omega)
      (by omega) hh (by decide +kernel) hn
  exact p94_11_whole_tail (a:=283) hn (by omega) hh (by decide)

theorem wide_over_230 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : WideEnough s m) (hj : 66 ≤ j) (hn : Necessary p next s i j k m L β ξ c y v) :
    93 ≤ j := by
  by_cases h81 : j ≤ 81
  · exact (p94_11_begin66 hp hc hs (by omega) h81 hn).elim
  by_cases h87 : j ≤ 87
  · exact (p94_11_begin82 hp hc hs (by omega) h87 hn).elim
  by_cases h91 : j ≤ 91
  · exact (p94_11_begin88 hp hc hs (by omega) h91 hn).elim
  by_cases h92 : j ≤ 92
  · exact (p94_11_begin92 hp hc hs (by omega) h92 hn).elim
  omega

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewRapidSecondChecks -/
section

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open GateCount
set_option maxHeartbeats 350000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z a b h : ℕ} {m L β ξ c y v : ℝ} {next : Bool}

theorem pass93_169 : 27 ≤ lowerRisk 35 169 193 103 := by decide +kernel
theorem pass93_194 : 27 ≤ lowerRisk 35 194 203 103 := by decide +kernel
theorem pass93_204 : 27 ≤ lowerRisk 35 204 206 103 := by decide +kernel
theorem pass104_180 : 27 ≤ lowerRisk 38 180 202 104 := by decide +kernel
theorem pass104_203 : 27 ≤ lowerRisk 38 203 209 104 := by decide +kernel
theorem pass105_181 : 27 ≤ lowerRisk 39 181 203 105 := by decide +kernel
theorem pass105_204 : 27 ≤ lowerRisk 39 204 211 105 := by decide +kernel
theorem pass106_182 : 27 ≤ lowerRisk 40 182 205 106 := by decide +kernel
theorem pass106_206 : 27 ≤ lowerRisk 40 206 213 106 := by decide +kernel
theorem pass107_183 : 27 ≤ lowerRisk 41 183 206 107 := by decide +kernel
theorem pass107_207 : 27 ≤ lowerRisk 41 207 214 107 := by decide +kernel
theorem pass108_184 : 27 ≤ lowerRisk 42 184 208 108 := by decide +kernel
theorem pass108_209 : 27 ≤ lowerRisk 42 209 216 108 := by decide +kernel
theorem pass109_185 : 27 ≤ lowerRisk 44 185 210 110 := by decide +kernel
theorem pass109_211 : 27 ≤ lowerRisk 44 211 218 110 := by decide +kernel
theorem pass109_219 : 27 ≤ lowerRisk 44 219 221 110 := by decide +kernel
theorem pass111_187 : 27 ≤ lowerRisk 47 187 214 111 := by decide +kernel
theorem pass111_215 : 27 ≤ lowerRisk 47 215 223 111 := by decide +kernel
theorem pass112_188 : 27 ≤ lowerRisk 48 188 216 112 := by decide +kernel
theorem pass112_217 : 27 ≤ lowerRisk 48 217 224 112 := by decide +kernel
theorem pass113_189 : 27 ≤ lowerRisk 49 189 217 113 := by decide +kernel
theorem pass113_218 : 27 ≤ lowerRisk 49 218 226 113 := by decide +kernel
theorem pass114_190 : 27 ≤ lowerRisk 55 190 224 118 := by decide +kernel
theorem pass114_225 : 27 ≤ lowerRisk 55 225 233 118 := by decide +kernel
theorem pass114_234 : 27 ≤ lowerRisk 55 234 236 118 := by decide +kernel
theorem pass119_195 : 27 ≤ lowerRisk 59 195 229 119 := by decide +kernel
theorem pass119_230 : 27 ≤ lowerRisk 59 230 239 119 := by decide +kernel
theorem pass120_196 : 27 ≤ lowerRisk 60 196 231 120 := by decide +kernel
theorem pass120_232 : 27 ≤ lowerRisk 60 232 240 120 := by decide +kernel
theorem pass121_197 : 27 ≤ lowerRisk 62 197 233 121 := by decide +kernel
theorem pass121_234 : 27 ≤ lowerRisk 62 234 242 121 := by decide +kernel
theorem pass122_198 : 27 ≤ lowerRisk 63 198 234 122 := by decide +kernel
theorem pass122_235 : 27 ≤ lowerRisk 63 235 244 122 := by decide +kernel
theorem pass123_199 : 27 ≤ lowerRisk 65 199 236 123 := by decide +kernel
theorem pass123_237 : 27 ≤ lowerRisk 65 237 246 123 := by decide +kernel
theorem pass124_200 : 27 ≤ lowerRisk 67 200 239 124 := by decide +kernel
theorem pass124_240 : 27 ≤ lowerRisk 67 240 248 124 := by decide +kernel
theorem pass125_201 : 27 ≤ lowerRisk 68 201 240 125 := by decide +kernel
theorem pass125_241 : 27 ≤ lowerRisk 68 241 250 125 := by decide +kernel
theorem pass126_202 : 27 ≤ lowerRisk 70 202 242 126 := by decide +kernel
theorem pass126_243 : 27 ≤ lowerRisk 70 243 252 126 := by decide +kernel
theorem pass127_203 : 27 ≤ lowerRisk 72 203 244 127 := by decide +kernel
theorem pass127_245 : 27 ≤ lowerRisk 72 245 254 127 := by decide +kernel
theorem pass128_204 : 27 ≤ lowerRisk 74 204 246 128 := by decide +kernel
theorem pass128_247 : 27 ≤ lowerRisk 74 247 256 128 := by decide +kernel
theorem pass129_205 : 27 ≤ lowerRisk 76 205 248 129 := by decide +kernel
theorem pass129_249 : 27 ≤ lowerRisk 76 249 258 129 := by decide +kernel
theorem pass130_206 : 27 ≤ lowerRisk 78 206 250 130 := by decide +kernel
theorem pass130_251 : 27 ≤ lowerRisk 78 251 261 130 := by decide +kernel
theorem pass131_207 : 27 ≤ lowerRisk 79 207 251 131 := by decide +kernel
theorem pass131_252 : 27 ≤ lowerRisk 79 252 262 131 := by decide +kernel
theorem pass132_208 : 27 ≤ lowerRisk 81 208 253 132 := by decide +kernel
theorem pass132_254 : 27 ≤ lowerRisk 81 254 264 132 := by decide +kernel
theorem pass133_209 : 27 ≤ lowerRisk 83 209 255 133 := by decide +kernel
theorem pass133_256 : 27 ≤ lowerRisk 83 256 266 133 := by decide +kernel
theorem pass134_210 : 27 ≤ lowerRisk 85 210 257 134 := by decide +kernel
theorem pass134_258 : 27 ≤ lowerRisk 85 258 268 134 := by decide +kernel
theorem pass135_211 : 27 ≤ lowerRisk 87 211 259 135 := by decide +kernel
theorem pass135_260 : 27 ≤ lowerRisk 87 260 270 135 := by decide +kernel
theorem pass136_212 : 27 ≤ lowerRisk 89 212 261 136 := by decide +kernel
theorem pass136_262 : 27 ≤ lowerRisk 89 262 272 136 := by decide +kernel
theorem pass137_213 : 27 ≤ lowerRisk 91 213 263 137 := by decide +kernel
theorem pass137_264 : 27 ≤ lowerRisk 91 264 274 137 := by decide +kernel
theorem pass138_214 : 27 ≤ lowerRisk 93 214 265 138 := by decide +kernel
theorem pass138_266 : 27 ≤ lowerRisk 93 266 276 138 := by decide +kernel
theorem pass139_215 : 27 ≤ lowerRisk 95 215 267 139 := by decide +kernel
theorem pass139_268 : 27 ≤ lowerRisk 95 268 278 139 := by decide +kernel
theorem pass140_216 : 27 ≤ lowerRisk 97 216 269 140 := by decide +kernel
theorem pass140_270 : 27 ≤ lowerRisk 97 270 280 140 := by decide +kernel
theorem pass141_217 : 27 ≤ lowerRisk 99 217 271 141 := by decide +kernel
theorem pass141_272 : 27 ≤ lowerRisk 99 272 282 141 := by decide +kernel
theorem pass142_218 : 27 ≤ lowerRisk 101 218 272 142 := by decide +kernel
theorem pass142_273 : 27 ≤ lowerRisk 101 273 284 142 := by decide +kernel

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end

/- V14NewRapidSecondBase -/
section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap GateCount
set_option maxHeartbeats 18000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h a b w q n : ℕ} {m L β ξ c y v : ℝ}

theorem second_shape (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k)
    (hn : Necessary p true s i j k m L β ξ c y v) (hh : j ≤ 142) :
    j+76 ≤ i ∧ i ≤ j+max 99 j ∧ k < 27 := by
  have hr := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have h₀ := risk_max s j
  have hx : i < j+176 := by
    by_contra! hi
    have h₃ := Nat.pow_le_pow_left (show 176 ≤ base i j by unfold base;omega) 2
    have h₄ := Nat.pow_le_pow_left (show j+1 ≤ 143 by omega) 2
    simp only [pow_two] at h₃ h₄
    omega
  refine ⟨h₁.2.2.1,?_,h₁.2.2.2.2⟩
  by_contra! hi
  have h₃ := Nat.pow_le_pow_left (show j+1 ≤ base i j by unfold base;omega) 2
  simp only [pow_two] at h₃
  apply h₂
  have ht : 4780 ≤ lengthMilli s i := by unfold lengthMilli;split_ifs <;> decide
  exact ⟨by omega, by intro;omega, by omega⟩

theorem second_block (hc : RowCode s m L β ξ c) (ha : β ≤ 0.20)
    (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hr : 27 ≤ lowerRisk z l u h) (hk : k < 27) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  have hb := (row_bounds hc).2.1
  have hg := (lowerRisk_le (z:=z) (u:=u) hi hj hl hn.indices.2.2.2.2.1).trans
    (mul_le_mul_of_nonneg_left (earnings_le hl hi hu hb ha hz) (sq_nonneg _))
  have hw := (hn.pressure _ 1 _ hm (Sharp.trialM_pos hz)
    (admissible (by omega : 100 ≤ l) hi hb) (by norm_num)).1
  have hs : (k:ℝ)+1 ≤ lowerRisk z l u h := by
    exact_mod_cast (show k+1 ≤ lowerRisk z l u h from hk.trans_le hr)
  unfold floorV at hg hw
  linarith only [hg,hw,hs]

theorem row_credit (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : a ≤ s) (ha : 40 ≤ a) (hw : w=76 ∨ (60 ≤ a ∧ w=100))
    (hj : b ≤ j) (ht : Lift.Valid (origin a-w) (origin a+b) q n) :
    β ≤ 0.20 ∧ Sharp.trialM (q+n) ≤ floorProb p s j m := by
  have hm : β ≤ 0.20 ∧ (w:ℝ)/40 ≤ m ∧ 0 < m := by
    rcases hw with rfl|⟨_,rfl⟩ <;> cases hc <;> first | omega | norm_num
  have hwo : w < origin a := by unfold origin;omega
  exact ⟨hm.1,(Lift.mass hp hwo hm.2.1 ht).trans (north hp hs hj hm.2.2)⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewRapidSecondFloor -/
section

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open GateCount
set_option maxHeartbeats 350000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z a b h : ℕ} {m L β ξ c y v : ℝ} {next : Bool}

theorem second93 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 40 ≤ s) (hj : 93 ≤ j) (hh : j ≤ 103)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=76) (q:=34) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu193 : i ≤ 193
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu193 hh pass93_169 hk hn
  by_cases hu203 : i ≤ 203
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu203 hh pass93_194 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass93_204 hk hn

theorem second104 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 40 ≤ s) (hj : 104 ≤ j) (hh : j ≤ 104)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=76) (q:=36) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu202 : i ≤ 202
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu202 hh pass104_180 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass104_203 hk hn

theorem second105 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 42 ≤ s) (hj : 105 ≤ j) (hh : j ≤ 105)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=76) (q:=37) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu203 : i ≤ 203
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu203 hh pass105_181 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass105_204 hk hn

theorem second106 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 44 ≤ s) (hj : 106 ≤ j) (hh : j ≤ 106)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=76) (q:=38) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu205 : i ≤ 205
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu205 hh pass106_182 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass106_206 hk hn

theorem second107 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 45 ≤ s) (hj : 107 ≤ j) (hh : j ≤ 107)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=76) (q:=39) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu206 : i ≤ 206
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu206 hh pass107_183 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass107_207 hk hn

theorem second108 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 47 ≤ s) (hj : 108 ≤ j) (hh : j ≤ 108)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=76) (q:=40) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu208 : i ≤ 208
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu208 hh pass108_184 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass108_209 hk hn

theorem second109 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 51 ≤ s) (hj : 109 ≤ j) (hh : j ≤ 110)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=76) (q:=42) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu210 : i ≤ 210
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu210 hh pass109_185 hk hn
  by_cases hu218 : i ≤ 218
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu218 hh pass109_211 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass109_219 hk hn

theorem second111 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 56 ≤ s) (hj : 111 ≤ j) (hh : j ≤ 111)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=76) (q:=45) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu214 : i ≤ 214
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu214 hh pass111_187 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass111_215 hk hn

theorem second112 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 58 ≤ s) (hj : 112 ≤ j) (hh : j ≤ 112)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=76) (q:=46) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu216 : i ≤ 216
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu216 hh pass112_188 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass112_217 hk hn

theorem second113 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 59 ≤ s) (hj : 113 ≤ j) (hh : j ≤ 113)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=76) (q:=47) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu217 : i ≤ 217
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu217 hh pass113_189 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass113_218 hk hn

theorem second114 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hj : 114 ≤ j) (hh : j ≤ 118)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=53) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu224 : i ≤ 224
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu224 hh pass114_190 hk hn
  by_cases hu233 : i ≤ 233
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu233 hh pass114_225 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass114_234 hk hn

theorem second119 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 64 ≤ s) (hj : 119 ≤ j) (hh : j ≤ 119)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=57) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu229 : i ≤ 229
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu229 hh pass119_195 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass119_230 hk hn

theorem second120 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 66 ≤ s) (hj : 120 ≤ j) (hh : j ≤ 120)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu231 : i ≤ 231
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu231 hh pass120_196 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass120_232 hk hn

theorem second121 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 69 ≤ s) (hj : 121 ≤ j) (hh : j ≤ 121)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=60) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu233 : i ≤ 233
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu233 hh pass121_197 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass121_234 hk hn

theorem second122 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 70 ≤ s) (hj : 122 ≤ j) (hh : j ≤ 122)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=61) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu234 : i ≤ 234
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu234 hh pass122_198 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass122_235 hk hn

theorem second123 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 73 ≤ s) (hj : 123 ≤ j) (hh : j ≤ 123)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=63) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu236 : i ≤ 236
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu236 hh pass123_199 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass123_237 hk hn

theorem second124 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 76 ≤ s) (hj : 124 ≤ j) (hh : j ≤ 124)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=65) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu239 : i ≤ 239
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu239 hh pass124_200 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass124_240 hk hn

theorem second125 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 77 ≤ s) (hj : 125 ≤ j) (hh : j ≤ 125)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=66) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu240 : i ≤ 240
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu240 hh pass125_201 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass125_241 hk hn

theorem second126 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 80 ≤ s) (hj : 126 ≤ j) (hh : j ≤ 126)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=68) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu242 : i ≤ 242
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu242 hh pass126_202 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass126_243 hk hn

theorem second127 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 83 ≤ s) (hj : 127 ≤ j) (hh : j ≤ 127)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=70) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu244 : i ≤ 244
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu244 hh pass127_203 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass127_245 hk hn

theorem second128 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 86 ≤ s) (hj : 128 ≤ j) (hh : j ≤ 128)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=72) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu246 : i ≤ 246
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu246 hh pass128_204 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass128_247 hk hn

theorem second129 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 89 ≤ s) (hj : 129 ≤ j) (hh : j ≤ 129)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=74) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu248 : i ≤ 248
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu248 hh pass129_205 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass129_249 hk hn

theorem second130 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 92 ≤ s) (hj : 130 ≤ j) (hh : j ≤ 130)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=76) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu250 : i ≤ 250
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu250 hh pass130_206 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass130_251 hk hn

theorem second131 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 93 ≤ s) (hj : 131 ≤ j) (hh : j ≤ 131)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=77) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu251 : i ≤ 251
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu251 hh pass131_207 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass131_252 hk hn

theorem second132 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 96 ≤ s) (hj : 132 ≤ j) (hh : j ≤ 132)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=79) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu253 : i ≤ 253
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu253 hh pass132_208 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass132_254 hk hn

theorem second133 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 99 ≤ s) (hj : 133 ≤ j) (hh : j ≤ 133)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=81) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu255 : i ≤ 255
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu255 hh pass133_209 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass133_256 hk hn

theorem second134 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 102 ≤ s) (hj : 134 ≤ j) (hh : j ≤ 134)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=84) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu257 : i ≤ 257
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu257 hh pass134_210 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass134_258 hk hn

theorem second135 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 104 ≤ s) (hj : 135 ≤ j) (hh : j ≤ 135)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=85) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu259 : i ≤ 259
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu259 hh pass135_211 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass135_260 hk hn

theorem second136 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 107 ≤ s) (hj : 136 ≤ j) (hh : j ≤ 136)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=87) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu261 : i ≤ 261
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu261 hh pass136_212 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass136_262 hk hn

theorem second137 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 110 ≤ s) (hj : 137 ≤ j) (hh : j ≤ 137)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=89) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu263 : i ≤ 263
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu263 hh pass137_213 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass137_264 hk hn

theorem second138 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 113 ≤ s) (hj : 138 ≤ j) (hh : j ≤ 138)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=92) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu265 : i ≤ 265
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu265 hh pass138_214 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass138_266 hk hn

theorem second139 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 115 ≤ s) (hj : 139 ≤ j) (hh : j ≤ 139)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=93) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu267 : i ≤ 267
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu267 hh pass139_215 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass139_268 hk hn

theorem second140 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 118 ≤ s) (hj : 140 ≤ j) (hh : j ≤ 140)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=96) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu269 : i ≤ 269
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu269 hh pass140_216 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass140_270 hk hn

theorem second141 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 121 ≤ s) (hj : 141 ≤ j) (hh : j ≤ 141)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=98) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu271 : i ≤ 271
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu271 hh pass141_217 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass141_272 hk hn

theorem second142 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 123 ≤ s) (hj : 142 ≤ j) (hh : j ≤ 142)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k) :
    ¬ Necessary p true s i j k m L β ξ c y v := by
  intro hn
  obtain ⟨hi,hu,hk⟩ := second_shape h₁ h₂ hn (by omega)
  obtain ⟨ha,hM⟩ := row_credit (w:=100) (q:=99) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  by_cases hu272 : i ≤ 272
  · exact second_block hc ha hM (by decide) (by decide) (by omega) hu272 hh pass142_218 hk hn
  exact second_block hc ha hM (by decide) (by decide) (by omega) (by omega) hh pass142_273 hk hn

/-- The second pass additionally has the first-pass geometric restrictions. -/
def secondJ (s : ℕ) :=
  if s < 40 then 93 else
  if s < 42 then 105 else
  if s < 44 then 106 else
  if s < 45 then 107 else
  if s < 47 then 108 else
  if s < 51 then 109 else
  if s < 56 then 111 else
  if s < 58 then 112 else
  if s < 59 then 113 else
  if s < 60 then 114 else
  if s < 64 then 119 else
  if s < 66 then 120 else
  if s < 69 then 121 else
  if s < 70 then 122 else
  if s < 73 then 123 else
  if s < 76 then 124 else
  if s < 77 then 125 else
  if s < 80 then 126 else
  if s < 83 then 127 else
  if s < 86 then 128 else
  if s < 89 then 129 else
  if s < 92 then 130 else
  if s < 93 then 131 else
  if s < 96 then 132 else
  if s < 99 then 133 else
  if s < 102 then 134 else
  if s < 104 then 135 else
  if s < 107 then 136 else
  if s < 110 then 137 else
  if s < 113 then 138 else
  if s < 115 then 139 else
  if s < 118 then 140 else
  if s < 121 then 141 else
  if s < 123 then 142 else
  143

private theorem p94_14_ite_bound {P : Prop} [Decidable P] {a b u : ℕ}
    (h₁ : P → a ≤ u) (h₂ : ¬ P → b ≤ u) : (if P then a else b) ≤ u := by
  by_cases h : P
  · rw [if_pos h]
    exact h₁ h
  rw [if_neg h]
  exact h₂ h

theorem at_least_secondJ (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (h₁ : firstOK i j k) (h₂ : ¬ secondOK s i j k)
    (hn : Necessary p true s i j k m L β ξ c y v) :
    secondJ s ≤ j := by
  have hj₀ := h₁.2.1
  unfold secondJ
  refine p94_14_ite_bound (fun h => by omega) (fun hs40 => ?_)
  have h103 : 104 ≤ j := by
    by_contra! h
    exact second93 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  have h104 : 105 ≤ j := by
    by_contra! h
    exact second104 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs42 => ?_)
  have h105 : 106 ≤ j := by
    by_contra! h
    exact second105 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs44 => ?_)
  have h106 : 107 ≤ j := by
    by_contra! h
    exact second106 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs45 => ?_)
  have h107 : 108 ≤ j := by
    by_contra! h
    exact second107 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs47 => ?_)
  have h108 : 109 ≤ j := by
    by_contra! h
    exact second108 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs51 => ?_)
  have h110 : 111 ≤ j := by
    by_contra! h
    exact second109 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs56 => ?_)
  have h111 : 112 ≤ j := by
    by_contra! h
    exact second111 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs58 => ?_)
  have h112 : 113 ≤ j := by
    by_contra! h
    exact second112 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs59 => ?_)
  have h113 : 114 ≤ j := by
    by_contra! h
    exact second113 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs60 => ?_)
  have h118 : 119 ≤ j := by
    by_contra! h
    exact second114 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs64 => ?_)
  have h119 : 120 ≤ j := by
    by_contra! h
    exact second119 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs66 => ?_)
  have h120 : 121 ≤ j := by
    by_contra! h
    exact second120 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs69 => ?_)
  have h121 : 122 ≤ j := by
    by_contra! h
    exact second121 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs70 => ?_)
  have h122 : 123 ≤ j := by
    by_contra! h
    exact second122 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs73 => ?_)
  have h123 : 124 ≤ j := by
    by_contra! h
    exact second123 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs76 => ?_)
  have h124 : 125 ≤ j := by
    by_contra! h
    exact second124 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs77 => ?_)
  have h125 : 126 ≤ j := by
    by_contra! h
    exact second125 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs80 => ?_)
  have h126 : 127 ≤ j := by
    by_contra! h
    exact second126 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs83 => ?_)
  have h127 : 128 ≤ j := by
    by_contra! h
    exact second127 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs86 => ?_)
  have h128 : 129 ≤ j := by
    by_contra! h
    exact second128 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs89 => ?_)
  have h129 : 130 ≤ j := by
    by_contra! h
    exact second129 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs92 => ?_)
  have h130 : 131 ≤ j := by
    by_contra! h
    exact second130 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs93 => ?_)
  have h131 : 132 ≤ j := by
    by_contra! h
    exact second131 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs96 => ?_)
  have h132 : 133 ≤ j := by
    by_contra! h
    exact second132 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs99 => ?_)
  have h133 : 134 ≤ j := by
    by_contra! h
    exact second133 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs102 => ?_)
  have h134 : 135 ≤ j := by
    by_contra! h
    exact second134 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs104 => ?_)
  have h135 : 136 ≤ j := by
    by_contra! h
    exact second135 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs107 => ?_)
  have h136 : 137 ≤ j := by
    by_contra! h
    exact second136 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs110 => ?_)
  have h137 : 138 ≤ j := by
    by_contra! h
    exact second137 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs113 => ?_)
  have h138 : 139 ≤ j := by
    by_contra! h
    exact second138 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs115 => ?_)
  have h139 : 140 ≤ j := by
    by_contra! h
    exact second139 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs118 => ?_)
  have h140 : 141 ≤ j := by
    by_contra! h
    exact second140 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs121 => ?_)
  have h141 : 142 ≤ j := by
    by_contra! h
    exact second141 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  refine p94_14_ite_bound (fun h => by omega) (fun hs123 => ?_)
  have h142 : 143 ≤ j := by
    by_contra! h
    exact second142 hp hc (by omega) (by omega) (by omega) h₁ h₂ hn
  exact h142

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end

/- V14NewRapidPoint -/
section

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open Finset
set_option maxHeartbeats 230000000
set_option maxRecDepth 52000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y v : ℝ} {next : Bool}

theorem priceShort : 23 ≤ credit (19+2) 190 113 5 := by decide +kernel
theorem priceMedium : 23 ≤ credit (22+2) 190 113 3 := by decide +kernel
theorem priceLong : 23 ≤ credit (24+3) 190 113 0 := by decide +kernel

/-- This block includes a second-pass cell at k=22. -/
theorem up_to_22 (hp : p.σ=5) (hs : s < 40)
    (hc : RowCode s m L β ξ c) (hk : k < 23) :
    ¬ Necessary p next s 190 113 k m L β ξ c y v := by
  apply exclude hp hc (by decide) (by decide)
  cases hc with
  | short =>
    exact ⟨76,5,⟨0,113,113,19,2,Nat.zero_le _,le_rfl,le_rfl,by decide,by decide +kernel,
      by decide,hk.trans_le priceShort⟩,by norm_num,by norm_num⟩
  | medium =>
    exact ⟨108,3,⟨0,113,113,22,2,Nat.zero_le _,le_rfl,le_rfl,by decide,by decide +kernel,
      by decide,hk.trans_le priceMedium⟩,by norm_num,by norm_num⟩
  | long =>
    exact ⟨146,0,⟨0,113,113,24,3,Nat.zero_le _,le_rfl,le_rfl,by decide,by decide +kernel,
      by decide,hk.trans_le priceLong⟩,by norm_num,by norm_num⟩
  | middle => omega
  | late => omega

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
