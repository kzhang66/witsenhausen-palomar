/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP94Depot022
public import WitsBenchmark.BP_V14CP94Depot007_M

@[expose] public section

/- V14NewRapidHighBefore120 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem p94_410_line120_131 : Range (Check 120 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_410_line120_137 : Range (Check 120 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_410_line120_143 : Range (Check 120 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_410_line120_149 : Range (Check 120 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_410_line120_155 : Range (Check 120 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_410_line120_161 : Range (Check 120 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_410_line120_167 : Range (Check 120 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_410_line120_173 : Range (Check 120 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_410_line120_179 : Range (Check 120 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_410_line120_185 : Range (Check 120 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_410_line120_191 : Range (Check 120 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_410_pass120 : Before 120 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_410_line120_131 p94_410_line120_137) p94_410_line120_143) p94_410_line120_149) p94_410_line120_155) p94_410_line120_161) p94_410_line120_167) p94_410_line120_173) p94_410_line120_179) p94_410_line120_185) p94_410_line120_191)

private theorem p94_410_line121_131 : Range (Check 121 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_410_line121_137 : Range (Check 121 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_410_line121_143 : Range (Check 121 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_410_line121_149 : Range (Check 121 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_410_line121_155 : Range (Check 121 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_410_line121_161 : Range (Check 121 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_410_line121_167 : Range (Check 121 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_410_line121_173 : Range (Check 121 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_410_line121_179 : Range (Check 121 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_410_line121_185 : Range (Check 121 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_410_line121_191 : Range (Check 121 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_410_pass121 : Before 121 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_410_line121_131 p94_410_line121_137) p94_410_line121_143) p94_410_line121_149) p94_410_line121_155) p94_410_line121_161) p94_410_line121_167) p94_410_line121_173) p94_410_line121_179) p94_410_line121_185) p94_410_line121_191)

private theorem p94_410_line122_131 : Range (Check 122 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_410_line122_137 : Range (Check 122 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_410_line122_143 : Range (Check 122 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_410_line122_149 : Range (Check 122 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_410_line122_155 : Range (Check 122 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_410_line122_161 : Range (Check 122 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_410_line122_167 : Range (Check 122 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_410_line122_173 : Range (Check 122 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_410_line122_179 : Range (Check 122 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_410_line122_185 : Range (Check 122 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_410_line122_191 : Range (Check 122 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_410_pass122 : Before 122 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_410_line122_131 p94_410_line122_137) p94_410_line122_143) p94_410_line122_149) p94_410_line122_155) p94_410_line122_161) p94_410_line122_167) p94_410_line122_173) p94_410_line122_179) p94_410_line122_185) p94_410_line122_191)

theorem partBefore120 : Range Before 120 123 := by
  intro s hs hu
  by_cases h120 : s=120
  · subst s; exact p94_410_pass120
  by_cases h121 : s=121
  · subst s; exact p94_410_pass121
  have h : s=122 := by omega
  subst s; exact p94_410_pass122

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighBefore123 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem p94_411_line123_131 : Range (Check 123 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_411_line123_137 : Range (Check 123 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_411_line123_143 : Range (Check 123 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_411_line123_149 : Range (Check 123 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_411_line123_155 : Range (Check 123 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_411_line123_161 : Range (Check 123 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_411_line123_167 : Range (Check 123 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_411_line123_173 : Range (Check 123 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_411_line123_179 : Range (Check 123 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_411_line123_185 : Range (Check 123 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_411_line123_191 : Range (Check 123 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_411_pass123 : Before 123 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_411_line123_131 p94_411_line123_137) p94_411_line123_143) p94_411_line123_149) p94_411_line123_155) p94_411_line123_161) p94_411_line123_167) p94_411_line123_173) p94_411_line123_179) p94_411_line123_185) p94_411_line123_191)

theorem partBefore123 : Range Before 123 124 := by
  intro s hs hu
  have h : s=123 := by omega
  subst s; exact p94_411_pass123

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighBefore -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

theorem allBefore : Range Before 93 124 :=
  appendRange partBefore93 (appendRange partBefore96 (appendRange partBefore99 (appendRange partBefore102 (appendRange partBefore105 (appendRange partBefore108 (appendRange partBefore111 (appendRange partBefore114 (appendRange partBefore117 (appendRange partBefore120 (partBefore123))))))))))

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighFinal -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near PacketEstimate
open Calc.Ray.Late
set_option maxHeartbeats 20000000
set_option maxRecDepth 36000
set_option Elab.async false
variable {p : Parameters} {s i j k b : ℕ} {m L β ξ c y w : ℝ}
variable {T : ℝ → ℝ} {a r q u : ℝ} {next : Bool}

theorem last_offset (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 131 ≤ j) (hn : Necessary p next s i j k m L β ξ c y w) : j ≤ i+15 := by
  rcases le_or_gt 194 j with hu|hu
  · exact Toll.wide_offset hp hc hs hu hn
  have h := allBefore s hs hn.indices.1 j hj hu
  by_contra! hd
  rcases le_or_gt 188 j with hx|hx
  · exact Toll.strip188 hp hc hs hx (by omega) hd h hn
  exact Toll.strip131 hp hc hs hj (by omega) hd h hn

theorem last_gap (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 131 ≤ j) (hn : Necessary p next s i j k m L β ξ c y w) :
    1000 ≤ spanGap i j ∧ j+22 ≤ i := by
  have he : ∀ t : Fin 124, Calc.Ray.stop t ≤ 224 := by decide +kernel
  have ht : Calc.Ray.stop s ≤ 224 := he ⟨s,hn.indices.1⟩
  have hj' := (Calc.Ray.restrict hp hc hn).trans_le ht
  have hg := Tight.end_pressure hp hc hs hj hj' (last_offset hp hc hs hj hn) hn
  refine ⟨hg,?_⟩
  unfold spanGap at hg
  omega

theorem last_risk (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 65 := by
  by_contra! hk
  have hu := retained hp hc hn (by omega) hk
  exact not_le.mpr hu.1 (last_gap hp hc hs hu.2.1 hn).1

theorem last_candidate (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Ioc (33.25:ℝ) 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.65 ∧
      (3.275 ≤ q → 0.55 ≤ u-(a+q) ∧ 5.005 ≤ u-a-0.2*q) := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [ha.1] : 10 ≤ a) ha.2
  have hs' : 93 ≤ s := by
    have hx := he.2
    unfold centerHi centerLo at hx
    have hy : (92:ℝ) < s := by linarith only [ha.1,hx]
    exact_mod_cast (show 92 < s by exact_mod_cast hy)
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  have hm := automatic_marks hi (by linarith only [ha.1])
  have hn := necessary ht hp hk hi ho hs he hb h₆ hm hq hu hc hh (next:=false) (by simp)
  have hy := last_risk hp (row_code hb h₄ h₆) hs' hn
  have hv := hh.vCell.2
  unfold floorV at hv
  have h₀ : (k:ℝ) ≤ 64 := by exact_mod_cast (show k ≤ 64 by omega)
  refine ⟨by linarith only [hv,h₀],?_⟩
  intro h
  obtain ⟨hl,hr⟩ := hh.qCell
  unfold node at hl hr
  have h₁ : (130:ℝ) < j := by linarith only [hr,h]
  have hj : 130 < j := by exact_mod_cast h₁
  obtain ⟨hg,hd⟩ := last_gap hp (row_code hb h₄ h₆) hs' hj hn
  unfold spanGap at hg
  have hx : (j:ℝ)+22 ≤ i := by exact_mod_cast hd
  have hx' : (j:ℝ)+1001 ≤ 5*i := by exact_mod_cast (show j+1001 ≤ 5*i by omega)
  have hD := hh.dCell.1
  unfold floorD node at hD
  exact ⟨by linarith only [hD,hx],by linarith only [hD,hl,hx']⟩

def lastKey (next : Bool) (s b i j k : ℕ) : Prop :=
  earlyKey next s b i j k ∧ (93 ≤ s → (next = false → k < 65) ∧
    (131 ≤ j → 1000 ≤ spanGap i j ∧ j+22 ≤ i))

instance (next : Bool) (s b i j k : ℕ) : Decidable (lastKey next s b i j k) := by
  unfold lastKey
  infer_instance

def LateGrid (p : Parameters) (next : Bool) : Prop :=
  ∀ (s : Fin 124) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 160),
    lastKey next s b i j k → ¬ check p next s b i j k

theorem remaining_iff_late (hp : p.σ=5) : Remaining p next ↔ LateGrid p next := by
  rw [remaining_iff_refined hp]
  constructor
  · exact fun h s b i j k h₀ => h s b i j k h₀.1
  intro h s b i j k h₀ he
  refine h s b i j k ⟨h₀,?_⟩ he
  intro hs
  obtain ⟨_,_,hn⟩ := Settle.restore he
  have hc := pack h₀.1.2.1
  refine ⟨?_,fun hj => last_gap hp hc hs hj hn⟩
  intro hx
  subst next
  exact last_risk hp hc hs hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewRapidHighFirst -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

def First (s : Nat) := Range (Check s 7000) 123 131
private theorem p94_414_row93 : Range (Check 93 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row94 : Range (Check 94 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row95 : Range (Check 95 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row96 : Range (Check 96 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row97 : Range (Check 97 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row98 : Range (Check 98 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row99 : Range (Check 99 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row100 : Range (Check 100 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row101 : Range (Check 101 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row102 : Range (Check 102 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row103 : Range (Check 103 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row104 : Range (Check 104 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row105 : Range (Check 105 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row106 : Range (Check 106 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row107 : Range (Check 107 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row108 : Range (Check 108 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row109 : Range (Check 109 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row110 : Range (Check 110 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row111 : Range (Check 111 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row112 : Range (Check 112 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row113 : Range (Check 113 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row114 : Range (Check 114 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row115 : Range (Check 115 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row116 : Range (Check 116 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row117 : Range (Check 117 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row118 : Range (Check 118 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row119 : Range (Check 119 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row120 : Range (Check 120 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row121 : Range (Check 121 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row122 : Range (Check 122 7000) 123 131 := fromFin (by decide +kernel)
private theorem p94_414_row123 : Range (Check 123 7000) 123 131 := fromFin (by decide +kernel)

theorem allFirst : Range First 93 124 := by
  intro s hs hu
  by_cases h93 : s=93
  · subst s; exact p94_414_row93
  by_cases h94 : s=94
  · subst s; exact p94_414_row94
  by_cases h95 : s=95
  · subst s; exact p94_414_row95
  by_cases h96 : s=96
  · subst s; exact p94_414_row96
  by_cases h97 : s=97
  · subst s; exact p94_414_row97
  by_cases h98 : s=98
  · subst s; exact p94_414_row98
  by_cases h99 : s=99
  · subst s; exact p94_414_row99
  by_cases h100 : s=100
  · subst s; exact p94_414_row100
  by_cases h101 : s=101
  · subst s; exact p94_414_row101
  by_cases h102 : s=102
  · subst s; exact p94_414_row102
  by_cases h103 : s=103
  · subst s; exact p94_414_row103
  by_cases h104 : s=104
  · subst s; exact p94_414_row104
  by_cases h105 : s=105
  · subst s; exact p94_414_row105
  by_cases h106 : s=106
  · subst s; exact p94_414_row106
  by_cases h107 : s=107
  · subst s; exact p94_414_row107
  by_cases h108 : s=108
  · subst s; exact p94_414_row108
  by_cases h109 : s=109
  · subst s; exact p94_414_row109
  by_cases h110 : s=110
  · subst s; exact p94_414_row110
  by_cases h111 : s=111
  · subst s; exact p94_414_row111
  by_cases h112 : s=112
  · subst s; exact p94_414_row112
  by_cases h113 : s=113
  · subst s; exact p94_414_row113
  by_cases h114 : s=114
  · subst s; exact p94_414_row114
  by_cases h115 : s=115
  · subst s; exact p94_414_row115
  by_cases h116 : s=116
  · subst s; exact p94_414_row116
  by_cases h117 : s=117
  · subst s; exact p94_414_row117
  by_cases h118 : s=118
  · subst s; exact p94_414_row118
  by_cases h119 : s=119
  · subst s; exact p94_414_row119
  by_cases h120 : s=120
  · subst s; exact p94_414_row120
  by_cases h121 : s=121
  · subst s; exact p94_414_row121
  by_cases h122 : s=122
  · subst s; exact p94_414_row122
  have h : s=123 := by omega
  subst s; exact p94_414_row123

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighMidPressure -/
section
/-! The upper effort bound and pressure cannot both hold on the
short signed-gap range at the last centers. No gain hypothesis is used. -/
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}

private theorem p94_415_midTile (hc : RowCode s m L β ξ c)
    (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z) (hb : β ≤ 0.20)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hx : 8800+(h+1)*(h+1) ≤ 400*K+(l-h)*(l-h))
    (hr : K ≤ lowerRisk z l u h)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  have he := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have h₁ : l-h ≤ base i j := by unfold base; omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have h₅ := risk_max s j
  have hk : k < K := by omega
  exact coarse hc hm hz hl hi hu hj (Or.inl hb) hr hk (fromCell hn)

private theorem p94_415_tile123 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 93 ≤ s) (hj : 123 ≤ j) (hh : j ≤ 125) (hd : j ≤ i+15) (hg : spanGap i j < 1000)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=74) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg
  by_cases h133 : i ≤ 133
  · exact p94_415_midTile (l:=108) (u:=133) (K:=62) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h195 : i ≤ 195
  · exact p94_415_midTile (l:=134) (u:=195) (K:=62) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact p94_415_midTile (l:=196) (u:=225) (K:=50) hc hm (by decide) hb
    (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_415_tile126 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 93 ≤ s) (hj : 126 ≤ j) (hh : j ≤ 130) (hd : j ≤ i+15) (hg : spanGap i j < 1000)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=75) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg
  by_cases h152 : i ≤ 152
  · exact p94_415_midTile (l:=111) (u:=152) (K:=65) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h207 : i ≤ 207
  · exact p94_415_midTile (l:=153) (u:=207) (K:=64) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact p94_415_midTile (l:=208) (u:=226) (K:=50) hc hm (by decide) hb
    (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn

theorem mid_pressure (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 123 ≤ j) (hh : j < 131) (hd : j ≤ i+15)
    (hn : Necessary p next s i j k m L β ξ c y w) : 1000 ≤ spanGap i j := by
  by_contra! hg
  by_cases h125 : j ≤ 125
  · exact p94_415_tile123 hp hc hs (by omega) h125 hd hg hn
  exact p94_415_tile126 hp hc hs (by omega) (by omega) hd hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Toll
open Calc.Ray.Late
set_option maxHeartbeats 150000000
set_option maxRecDepth 38000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ}
variable {m L β ξ c y w : ℝ} {next : Bool}

theorem strip123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 130) (hd : i+15 < j)
    (ht : Check s 7000 j) (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=74) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  exact reject (z:=76) (l:=101) (u:=114) (B:=2) (d:=28) (g:=374)
    hp hc hs ht hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Toll
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end

/- V14NewRapidHighMidBands -/
section
/-! The first round on closed bands of large risk. The only numerical
checks are at rectangle corners, using monotonicity of the tail bounds. -/
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 24000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem p94_416_midBound50_0 : Band high50 60 36325 47000 0 2250 4473 := by decide +kernel
private theorem p94_416_midBound50_1 : Band high50 60 36325 47000 2250 3400 2757 := by decide +kernel
private theorem p94_416_midBound50_2 : Band high50 60 36325 47000 3400 3750 2218 := by decide +kernel
private theorem p94_416_midBound50_3 : Band high50 60 36325 47000 3750 3825 2087 := by decide +kernel

theorem mid50 (hp : p.σ=5) (hr : 36325 ≤ radius s j)
    (hg : 1100 ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hd : i ≤ j+153)
    (hk : 60 ≤ k) (hu : k < 80) :
    ¬ Necessary p false s i j k m L β ξ c y w := by
  intro hn
  have hs := hn.indices.1
  have hj := hn.indices.2.2.2.2.1
  have hR : radius s j ≤ 47000 := by unfold radius; omega
  have hg' : 20*high50.m ≤ FineGate.Force.spanGap i j := hg
  have hi : i ≤ 416 := by omega
  have hk' : k ≤ high50.k := Nat.le_of_lt_succ hu
  by_cases h0 : i ≤ j+90
  · exact exclude hp high50_ok p94_416_midBound50_0 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h1 : i ≤ j+136
  · exact exclude hp high50_ok p94_416_midBound50_1 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h2 : i ≤ j+150
  · exact exclude hp high50_ok p94_416_midBound50_2 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  exact exclude hp high50_ok p94_416_midBound50_3 hg' hij hi hr hR
    (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn

private theorem p94_416_midBound51_0 : Band high51 60 36325 47000 0 1800 4473 := by decide +kernel
private theorem p94_416_midBound51_1 : Band high51 60 36325 47000 1800 2500 3021 := by decide +kernel

theorem mid51 (hp : p.σ=5) (hr : 36325 ≤ radius s j)
    (hg : 1000 ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hd : i ≤ j+100)
    (hk : 60 ≤ k) (hu : k < 80) :
    ¬ Necessary p false s i j k m L β ξ c y w := by
  intro hn
  have hs := hn.indices.1
  have hj := hn.indices.2.2.2.2.1
  have hR : radius s j ≤ 47000 := by unfold radius; omega
  have hg' : 20*high51.m ≤ FineGate.Force.spanGap i j := hg
  have hi : i ≤ 416 := by omega
  have hk' : k ≤ high51.k := Nat.le_of_lt_succ hu
  by_cases h0 : i ≤ j+72
  · exact exclude hp high51_ok p94_416_midBound51_0 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  exact exclude hp high51_ok p94_416_midBound51_1 hg' hij hi hr hR
    (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
open Wits.Gaussian.V14.Geo.OuterTrial.Gain
end

/- V14NewRapidHighMiddle -/
section

/-! First-round gains on the next five risk rows. The long-displacement
estimate uses the 5.45 cone bound together with the actual trial. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near PacketEstimate
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 24000000
set_option maxRecDepth 38000
set_option Elab.async false
variable {p : Parameters} {s i j k b : ℕ} {m L β ξ c y w : ℝ}
variable {T : ℝ → ℝ} {a r q u : ℝ} {next : Bool}

theorem mid_gap (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 123 ≤ j) (hn : Necessary p next s i j k m L β ξ c y w) :
    1000 ≤ spanGap i j ∧ j+22 ≤ i := by
  rcases le_or_gt 131 j with hu|hu
  · exact last_gap hp hc hs hu hn
  have hd : j ≤ i+15 := by
    by_contra! hd
    exact Toll.strip123 hp hc hs hj (by omega) hd (allFirst s hs hn.indices.1 j hj hu) hn
  have hg := Tight.mid_pressure hp hc hs hj hu hd hn
  refine ⟨hg,?_⟩
  unfold spanGap at hg
  omega

private theorem p94_417_mid_distance (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hk : 60 ≤ k) (hn : Necessary p false s i j k m L β ξ c y w) : i ≤ j+153 := by
  by_contra! hi
  have hd : 154 ≤ base i j := by unfold base; omega
  have h₂ := Nat.mul_le_mul hd hd
  have hj : 194 ≤ j := by
    by_contra! hj
    have hr := risk_max s j
    have he := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
    have ha : j+1 ≤ 194 := by omega
    have hb := Nat.mul_le_mul ha ha
    omega
  have hk' : FineGate.RayCap.boundary 5450 i j ≤ k := by
    unfold FineGate.RayCap.boundary
    split
    · exact Nat.zero_le _
    rw [pow_two (base i j)]
    omega
  have ht := allBeyond s hs hn.indices.1 j hj (Calc.Ray.restrict hp hc hn)
  have hy := hn.cone
  rw [←cone_cost_mean hp] at hy
  have hx := (bill_upper hp hs hc ht (FineGate.RayCap.price hk')).trans_le hy
  linarith only [hx,hn.trial,hn.nonneg]

private theorem p94_417_offset_of_small {t d h K : ℕ}
    (hn : Necessary p false s i j k m L β ξ c y w)
    (hs : spanGap i j < t) (hk : K ≤ k)
    (he : t < 4*h+5*(d+1)) (ht : 8800+h*h ≤ 400*K+(d+1)*(d+1)) :
    i ≤ j+d := by
  by_contra! hi
  unfold spanGap at hs
  have hx : j+1 ≤ h := by omega
  have hu := Nat.mul_le_mul hx hx
  have hc := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have hb : d+1 ≤ GateCount.base i j := by unfold GateCount.base; omega
  have hl := Nat.mul_le_mul hb hb
  have hr := risk_max s j
  omega

theorem mid_risk (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 60 := by
  by_contra! hk
  have hu : k < 80 := lt_of_lt_of_le (last_risk hp hc hs hn) (by decide)
  have hj : 123 ≤ j := by
    by_contra! hj
    have h := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
    have hr := risk_max s j
    have ha : j+1 ≤ 123 := by omega
    have hb := Nat.mul_le_mul ha ha
    omega
  obtain ⟨hg,hd⟩ := mid_gap hp hc hs hj hn
  have hr : 36325 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius; omega
  rcases le_or_gt 1100 (spanGap i j) with hl|hl
  · exact mid50 hp hr hl (by omega) (p94_417_mid_distance hp hc hs hk hn) hk hu hn
  have he : i ≤ j+100 := p94_417_offset_of_small (h:=149) hn hl hk (by decide) (by decide)
  exact mid51 hp hr hg (by omega) he hk hu hn

theorem mid_candidate (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Ioc (33.25:ℝ) 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.60 ∧
      (3.075 ≤ q → 0.55 ≤ u-(a+q) ∧ 5.005 ≤ u-a-0.2*q) := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [ha.1] : 10 ≤ a) ha.2
  have hs' : 93 ≤ s := by
    have hx := he.2
    unfold centerHi centerLo at hx
    have hy : (92:ℝ) < s := by linarith only [ha.1,hx]
    exact_mod_cast (show 92 < s by exact_mod_cast hy)
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  have hm := automatic_marks hi (by linarith only [ha.1])
  have hn := necessary ht hp hk hi ho hs he hb h₆ hm hq hu hc hh (next:=false) (by simp)
  have hy := mid_risk hp (row_code hb h₄ h₆) hs' hn
  have hv := hh.vCell.2
  unfold floorV at hv
  have h₀ : (k:ℝ) ≤ 59 := by exact_mod_cast (show k ≤ 59 by omega)
  refine ⟨by linarith only [hv,h₀],?_⟩
  intro h
  obtain ⟨hl,hr⟩ := hh.qCell
  unfold node at hl hr
  have h₁ : (122:ℝ) < j := by linarith only [hr,h]
  have hj : 122 < j := by exact_mod_cast h₁
  obtain ⟨hg,hd⟩ := mid_gap hp (row_code hb h₄ h₆) hs' hj hn
  unfold spanGap at hg
  have hx : (j:ℝ)+22 ≤ i := by exact_mod_cast hd
  have hx' : (j:ℝ)+1001 ≤ 5*i := by exact_mod_cast (show j+1001 ≤ 5*i by omega)
  have hD := hh.dCell.1
  unfold floorD node at hD
  exact ⟨by linarith only [hD,hx],by linarith only [hD,hl,hx']⟩

def midKey (next : Bool) (s b i j k : ℕ) : Prop :=
  lastKey next s b i j k ∧ (93 ≤ s → (next = false → k < 60) ∧
    (123 ≤ j → 1000 ≤ spanGap i j ∧ j+22 ≤ i))

instance (next : Bool) (s b i j k : ℕ) : Decidable (midKey next s b i j k) := by
  unfold midKey
  infer_instance

def MidGrid (p : Parameters) (next : Bool) : Prop :=
  ∀ (s : Fin 124) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 160),
    midKey next s b i j k → ¬ check p next s b i j k

theorem remaining_iff_mid (hp : p.σ=5) : Remaining p next ↔ MidGrid p next := by
  rw [remaining_iff_late hp]
  constructor
  · exact fun h s b i j k h₀ => h s b i j k h₀.1
  intro h s b i j k h₀ he
  refine h s b i j k ⟨h₀,?_⟩ he
  intro hs
  obtain ⟨_,_,hn⟩ := Settle.restore he
  have hc := pack h₀.1.1.2.1
  refine ⟨?_,fun hj => mid_gap hp hc hs hj hn⟩
  intro hx
  subst next
  exact mid_risk hp hc hs hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewRapidHighLower -/
section

/-! For the last 31 centers there is a common lower bound on the jump,
without a prior assumption on either the sign or size of displacement. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near PacketEstimate
open Calc.Ray.Late
set_option maxHeartbeats 24000000
set_option maxRecDepth 38000
set_option Elab.async false
variable {p : Parameters} {s i j k b : ℕ} {m L β ξ c y w : ℝ}
variable {T : ℝ → ℝ} {a r q u : ℝ} {next : Bool}

theorem low_removed (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hn : Necessary p next s i j k m L β ξ c y w) : 123 ≤ j := by
  by_contra! hu
  have hj := Tight.hundred_one hp hc hs hn
  have hd : j+5 ≤ i := by
    by_contra! ht
    obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=66) (n:=2) hp hc hs
      (by decide) (by decide) hj (by decide +kernel)
    have hb := allRaw s hs hn.indices.1 j hj hu
    exact Toll.reject_early (z:=68) (l:=101) (u:=126) (B:=2) (d:=20) (g:=382)
      hp hc hs hb hm (by decide) (by decide) hn.indices.2.1 (by omega)
      (show j ≤ 122 by omega) (by decide +kernel) hn
  rcases le_or_gt 107 j with h|h
  · exact Tight.low107 hp hc hs h (by omega) hd hn
  exact Tight.low101 hp hc hs hj (by omega) hd hn

theorem lower_bound (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hn : Necessary p next s i j k m L β ξ c y w) :
    133 ≤ j ∧ 1000 ≤ spanGap i j ∧ j+22 ≤ i := by
  have hj := low_removed hp hc hs hn
  obtain ⟨hg,hd⟩ := mid_gap hp hc hs hj hn
  refine ⟨?_,hg,hd⟩
  by_contra! hu
  rcases le_or_gt 131 j with h|h
  · exact Tight.low131 hp hc hs h (by omega) hd hn
  exact Tight.low123 hp hc hs hj (by omega) hd hn

theorem lower_candidate (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Ioc (33.25:ℝ) 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.60 ∧ 3.325 ≤ q ∧ 0.55 ≤ u-(a+q) ∧ 5.005 ≤ u-a-0.2*q := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [ha.1] : 10 ≤ a) ha.2
  have hs' : 93 ≤ s := by
    have hx := he.2
    unfold centerHi centerLo at hx
    have hy : (92:ℝ) < s := by linarith only [ha.1,hx]
    exact_mod_cast (show 92 < s by exact_mod_cast hy)
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  have hm := automatic_marks hi (by linarith only [ha.1])
  have hn := necessary ht hp hk hi ho hs he hb h₆ hm hq hu hc hh (next:=false) (by simp)
  have hj := (lower_bound hp (row_code hb h₄ h₆) hs' hn).1
  have hx : (133:ℝ) ≤ j := by exact_mod_cast hj
  have hl := hh.qCell.1
  unfold node at hl
  have he' : 3.325 ≤ q := by linarith only [hl,hx]
  obtain ⟨hv,hd⟩ := mid_candidate ht hp hk hi ha ho hq hu hc
  exact ⟨hv,he',hd (by linarith only [he'])⟩

def lowerKey (next : Bool) (s b i j k : ℕ) : Prop :=
  midKey next s b i j k ∧ (93 ≤ s → 133 ≤ j ∧ 1000 ≤ spanGap i j ∧ j+22 ≤ i)

instance (next : Bool) (s b i j k : ℕ) : Decidable (lowerKey next s b i j k) := by
  unfold lowerKey
  infer_instance

def LowerGrid (p : Parameters) (next : Bool) : Prop :=
  ∀ (s : Fin 124) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 160),
    lowerKey next s b i j k → ¬ check p next s b i j k

theorem remaining_iff_lower (hp : p.σ=5) : Remaining p next ↔ LowerGrid p next := by
  rw [remaining_iff_mid hp]
  constructor
  · exact fun h s b i j k h₀ => h s b i j k h₀.1
  intro h s b i j k h₀ he
  refine h s b i j k ⟨h₀,?_⟩ he
  intro hs
  obtain ⟨_,_,hn⟩ := Settle.restore he
  exact lower_bound hp (pack h₀.1.1.1.2.1) hs hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewRapidHighStep -/
section
/-! The first round on closed bands of large risk. The only numerical
checks are at rectangle corners, using monotonicity of the tail bounds. -/
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 24000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem p94_419_stepBound51_0 : Band high51 52 36500 47000 0 1025 4473 := by decide +kernel
private theorem p94_419_stepBound51_1 : Band high51 52 36500 47000 1025 1625 3564 := by decide +kernel
private theorem p94_419_stepBound51_2 : Band high51 52 36500 47000 1625 1875 3134 := by decide +kernel

theorem under52 (hp : p.σ=5) (hr : 36500 ≤ radius s j)
    (hg : 1000 ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hd : i ≤ j+75)
    (hk : 52 ≤ k) (hu : k < 80) :
    ¬ Necessary p false s i j k m L β ξ c y w := by
  intro hn
  have hs := hn.indices.1
  have hj := hn.indices.2.2.2.2.1
  have hR : radius s j ≤ 47000 := by unfold radius; omega
  have hg' : 20*high51.m ≤ FineGate.Force.spanGap i j := hg
  have hi : i ≤ 416 := by omega
  have hk' : k ≤ high51.k := Nat.le_of_lt_succ hu
  by_cases h0 : i ≤ j+41
  · exact exclude hp high51_ok p94_419_stepBound51_0 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h1 : i ≤ j+65
  · exact exclude hp high51_ok p94_419_stepBound51_1 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  exact exclude hp high51_ok p94_419_stepBound51_2 hg' hij hi hr hR
    (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
open Wits.Gaussian.V14.Geo.OuterTrial.Gain


namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight
set_option maxHeartbeats 24000000
set_option maxRecDepth 38000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ} {next : Bool}

theorem near133 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 133 ≤ j) (hh : j ≤ 167) (hd : i < j+76)
    (hg : 1000 ≤ spanGap i j) (hk : k < 52)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=78) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg
  by_cases h239 : i ≤ 239
  · exact coarse (K:=52) (l:=227) (u:=239) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)
  exact coarse (K:=52) (l:=240) (u:=242) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)

theorem near168 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 168 ≤ j) (hh : j ≤ 182) (hd : i < j+76)
    (hg : 1000 ≤ spanGap i j) (hk : k < 52)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=91) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg
  by_cases h252 : i ≤ 252
  · exact coarse (K:=52) (l:=234) (u:=252) hc hm (by decide) (by decide)
      (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)
  exact coarse (K:=52) (l:=253) (u:=257) hc hm (by decide) (by decide)
    (by omega) (by omega) hh (Or.inl hb) (by decide +kernel) hk (fromCell hn)

theorem near_price (hg : priceGate i j k) (hl : j ≤ i)
    (hd : i < j+76) (hk : k < 52) : j ≤ 182 := by
  by_contra! hj
  have hh : 4*(j:ℤ)^2 < 2000*((k:ℤ)+1)+
      5*(if 0 ≤ (i:ℤ)-j then ((i:ℤ)-j+1)^2 else ((i:ℤ)-j)^2) := hg.2.2
  rw [if_pos (by omega : 0 ≤ (i:ℤ)-j)] at hh
  have hb := pow_le_pow_left₀ (by omega : 0 ≤ (i:ℤ)-j+1)
    (by omega : (i:ℤ)-j+1 ≤ 76) 2
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 183)
    (by omega : (183:ℤ) ≤ j) 2
  have hk' : (k:ℤ)+1 ≤ 52 := by omega
  linarith only [hh,hb,ht,hk']

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end

/- V14NewRapidHighStride -/
section
/-! The first four geometric exclusions in E.10 hold throughout the last
31 center intervals. In this region TestOne is equivalent to the risk cut. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near PacketEstimate
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 24000000
set_option maxRecDepth 38000
set_option Elab.async false
variable {p : Parameters} {s i j k b : ℕ} {m L β ξ c y w : ℝ}
variable {T : ℝ → ℝ} {a r q u : ℝ} {next : Bool}

theorem first_stride (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+76 ≤ i := by
  by_contra! hd
  obtain ⟨hj,hg,hi⟩ := lower_bound hp hc hs hn
  have hk : k < 52 := by
    by_contra! hk
    have hr : 36500 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius; omega
    have hu := mid_risk hp hc hs hn
    exact Gain.Rapid.under52 hp hr hg (by omega) (by omega) hk (by omega) hn
  have hu := Tight.near_price hn.gate (by omega) hd hk
  rcases le_or_gt 168 j with h|h
  · exact Tight.near168 hp hc hs h hu hd hg hk hn
  exact Tight.near133 hp hc hs hj (by omega) hd hg hk hn

theorem first_geometry (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    133 ≤ j ∧ 1000 ≤ spanGap i j ∧ j+76 ≤ i ∧ i < j+225 ∧ k < 60 := by
  obtain ⟨hj,hg,_⟩ := lower_bound hp hc hs hn
  exact ⟨hj,hg,first_stride hp hc hs hn,Calc.Ray.upper_displacement hp hc hn,mid_risk hp hc hs hn⟩

theorem first_iff_risk (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : TestOne i j k ↔ k < 27 := by
  rw [← first_exact]
  obtain ⟨hj,hg,hd,hu,_⟩ := first_geometry hp hc hs hn
  unfold firstOK
  rw [if_neg (show ¬j < 120 by omega)]
  unfold spanGap at hg
  omega

theorem stride_candidate (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Ioc (33.25:ℝ) 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.60 ∧ 3.325 ≤ q ∧ u-(a+q) ∈ Ico (1.9:ℝ) 5.625 ∧
      5.005 ≤ u-a-0.2*q ∧ 4.2 < u-leftSignal T (a+q) := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [ha.1] : 10 ≤ a) ha.2
  have hs' : 93 ≤ s := by
    have hx := he.2
    unfold centerHi centerLo at hx
    have hy : (92:ℝ) < s := by linarith only [ha.1,hx]
    exact_mod_cast (show 92 < s by exact_mod_cast hy)
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  have hm := automatic_marks hi (by linarith only [ha.1])
  have hn := necessary ht hp hk hi ho hs he hb h₆ hm hq hu hc hh (next:=false) (by simp)
  obtain ⟨_,hg,hd,hd',_⟩ := first_geometry hp (row_code hb h₄ h₆) hs' hn
  obtain ⟨hV,hq',_,hL⟩ := lower_candidate ht hp hk hi ha ho hq hu hc
  have hx : (j:ℝ)+76 ≤ i := by exact_mod_cast hd
  have hx' : (i:ℝ) ≤ (j:ℝ)+224 := by exact_mod_cast (show i ≤ j+224 by omega)
  have hD := hh.dCell
  unfold floorD node at hD
  refine ⟨hV,hq',⟨by linarith only [hD.1,hx],by linarith only [hD.2,hx']⟩,hL,?_⟩
  have hh' := (gap_valid hh hq (show u-a=u-(a+q)+q by ring) hc.gap).1
  have hg' := (span_lower hh.signal.1 hh.offset.2).trans hh'
  have h₁ : (1000:ℝ) ≤ spanGap i j := by exact_mod_cast hg
  linarith only [hg',h₁]

def strideKey (next : Bool) (s b i j k : ℕ) : Prop :=
  lowerKey next s b i j k ∧ (93 ≤ s → next = false → j+76 ≤ i ∧ i < j+225)

instance (next : Bool) (s b i j k : ℕ) : Decidable (strideKey next s b i j k) := by
  unfold strideKey
  infer_instance

def StrideGrid (p : Parameters) (next : Bool) : Prop :=
  ∀ (s : Fin 124) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 160),
    strideKey next s b i j k → ¬ check p next s b i j k

theorem remaining_iff_stride (hp : p.σ=5) : Remaining p next ↔ StrideGrid p next := by
  rw [remaining_iff_lower hp]
  constructor
  · exact fun h s b i j k h₀ => h s b i j k h₀.1
  intro h s b i j k h₀ he
  refine h s b i j k ⟨h₀,?_⟩ he
  intro hs hx
  subst next
  obtain ⟨_,_,hn⟩ := Settle.restore he
  have hc := pack h₀.1.1.1.1.2.1
  exact ⟨first_stride hp hc hs hn,Calc.Ray.upper_displacement hp hc hn⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewRapidHigh500Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High500
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_426_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High500
end

/- V14NewRapidHigh500 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_427_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high500 : Quote := ⟨50,59,30,1337388945343942400,352365790091702995,715,358,75,103283393593330679808⟩
theorem high500_ok : Good high500 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_427_use_entries (q:=high500) (h:=675) (by decide +kernel) Acc.High500.trialOK_here Acc.High500.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewRapidHigh600Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High600
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_433_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High600
end

/- V14NewRapidHigh600 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_434_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high600 : Quote := ⟨60,59,23,1567973246265312000,233112328271423016,659,371,65,142947381954091745280⟩
theorem high600_ok : Good high600 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_434_use_entries (q:=high600) (h:=625) (by decide +kernel) Acc.High600.trialOK_here Acc.High600.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewRapidHighHalfBands -/
section
/-! The first round on closed bands of large risk. The only numerical
checks are at rectangle corners, using monotonicity of the tail bounds. -/
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 24000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem p94_435_halfBound500_0 : Band high500 49 36575 47000 0 1200 3873 := by decide +kernel
private theorem p94_435_halfBound500_1 : Band high500 49 36575 47000 1200 2100 2855 := by decide +kernel
private theorem p94_435_halfBound500_2 : Band high500 49 36575 47000 2100 2575 2306 := by decide +kernel
private theorem p94_435_halfBound500_3 : Band high500 49 36575 47000 2575 2800 2076 := by decide +kernel
private theorem p94_435_halfBound500_4 : Band high500 49 36575 47000 2800 2875 1980 := by decide +kernel
private theorem p94_435_halfBound500_5 : Band high500 49 36575 47000 2875 2900 1949 := by decide +kernel

theorem half500 (hp : p.σ=5) (hr : 36575 ≤ radius s j)
    (hg : 1000 ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hd : i ≤ j+116)
    (hk : 49 ≤ k) (hu : k < 60) :
    ¬ Necessary p false s i j k m L β ξ c y w := by
  intro hn
  have hs := hn.indices.1
  have hj := hn.indices.2.2.2.2.1
  have hR : radius s j ≤ 47000 := by unfold radius; omega
  have hg' : 20*high500.m ≤ FineGate.Force.spanGap i j := hg
  have hi : i ≤ 416 := by omega
  have hk' : k ≤ high500.k := Nat.le_of_lt_succ hu
  by_cases h0 : i ≤ j+48
  · exact exclude hp high500_ok p94_435_halfBound500_0 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h1 : i ≤ j+84
  · exact exclude hp high500_ok p94_435_halfBound500_1 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h2 : i ≤ j+103
  · exact exclude hp high500_ok p94_435_halfBound500_2 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h3 : i ≤ j+112
  · exact exclude hp high500_ok p94_435_halfBound500_3 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h4 : i ≤ j+115
  · exact exclude hp high500_ok p94_435_halfBound500_4 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  exact exclude hp high500_ok p94_435_halfBound500_5 hg' hij hi hr hR
    (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn

private theorem p94_435_halfBound600_0 : Band high600 49 36575 47000 0 1650 3873 := by decide +kernel
private theorem p94_435_halfBound600_1 : Band high600 49 36575 47000 1650 3150 2560 := by decide +kernel
private theorem p94_435_halfBound600_2 : Band high600 49 36575 47000 3150 4000 1843 := by decide +kernel
private theorem p94_435_halfBound600_3 : Band high600 49 36575 47000 4000 4200 1568 := by decide +kernel

theorem half600 (hp : p.σ=5) (hr : 36575 ≤ radius s j)
    (hg : 1200 ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hd : i ≤ j+168)
    (hk : 49 ≤ k) (hu : k < 60) :
    ¬ Necessary p false s i j k m L β ξ c y w := by
  intro hn
  have hs := hn.indices.1
  have hj := hn.indices.2.2.2.2.1
  have hR : radius s j ≤ 47000 := by unfold radius; omega
  have hg' : 20*high600.m ≤ FineGate.Force.spanGap i j := hg
  have hi : i ≤ 416 := by omega
  have hk' : k ≤ high600.k := Nat.le_of_lt_succ hu
  by_cases h0 : i ≤ j+66
  · exact exclude hp high600_ok p94_435_halfBound600_0 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h1 : i ≤ j+126
  · exact exclude hp high600_ok p94_435_halfBound600_1 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h2 : i ≤ j+160
  · exact exclude hp high600_ok p94_435_halfBound600_2 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  exact exclude hp high600_ok p94_435_halfBound600_3 hg' hij hi hr hR
    (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
open Wits.Gaussian.V14.Geo.OuterTrial.Gain
end

/- V14NewRapidHighHalfResult -/
section

/-! A second application of the gain bound with smaller risk cap.
For a gap below six the upper effort comparison limits the displacement.
Otherwise the new large-gap price is effective over the whole range. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near PacketEstimate
open Wits.Gaussian.V14.Outer.Gap
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 24000000
set_option maxRecDepth 38000
set_option Elab.async false
variable {p : Parameters} {s i j k b : ℕ} {m L β ξ c y w : ℝ}
variable {T : ℝ → ℝ} {a r q u : ℝ} {next : Bool}

private theorem p94_436_half_distance (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hk : 49 ≤ k) (hn : Necessary p false s i j k m L β ξ c y w) : i ≤ j+168 := by
  by_contra! hi
  have hd : 169 ≤ base i j := by unfold base; omega
  have h₂ := Nat.mul_le_mul hd hd
  have hj : 194 ≤ j := by
    by_contra! hj
    have hr := risk_max s j
    have he := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
    have ha : j+1 ≤ 194 := by omega
    have hb := Nat.mul_le_mul ha ha
    omega
  have hk' : FineGate.RayCap.boundary 5450 i j ≤ k := by
    unfold FineGate.RayCap.boundary
    split
    · exact Nat.zero_le _
    rw [pow_two (base i j)]
    omega
  have ht := allBeyond s hs hn.indices.1 j hj (Calc.Ray.restrict hp hc hn)
  have hy := hn.cone
  rw [←cone_cost_mean hp] at hy
  have hx := (bill_upper hp hs hc ht (FineGate.RayCap.price hk')).trans_le hy
  linarith only [hx,hn.trial,hn.nonneg]

private theorem p94_436_half_small {t d h K : ℕ}
    (hn : Necessary p false s i j k m L β ξ c y w)
    (hs : spanGap i j < t) (hk : K ≤ k)
    (he : t < 4*h+5*(d+1)) (ht : 8800+h*h ≤ 400*K+(d+1)*(d+1)) :
    i ≤ j+d := by
  by_contra! hi
  unfold spanGap at hs
  have hx : j+1 ≤ h := by omega
  have hu := Nat.mul_le_mul hx hx
  have hc := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have hb : d+1 ≤ GateCount.base i j := by unfold GateCount.base; omega
  have hl := Nat.mul_le_mul hb hb
  have hr := risk_max s j
  omega


theorem half_risk (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 49 := by
  by_contra! hk
  obtain ⟨hj,hg,hd,_,hu⟩ := first_geometry hp hc hs hn
  have hr : 36575 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius; omega
  rcases le_or_gt 1200 (spanGap i j) with hl|hl
  · exact half600 hp hr hl (by omega) (p94_436_half_distance hp hc hs hk hn) hk hu hn
  have he : i ≤ j+116 := p94_436_half_small (h:=154) hn hl hk (by decide) (by decide)
  exact half500 hp hr hg (by omega) he hk hu hn

theorem half_candidate (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Ioc (33.25:ℝ) 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.49 ∧ 3.325 ≤ q ∧ u-(a+q) ∈ Ico (1.9:ℝ) 5.625 ∧
      5.005 ≤ u-a-0.2*q ∧ 4.2 < u-leftSignal T (a+q) := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [ha.1] : 10 ≤ a) ha.2
  have hs' : 93 ≤ s := by
    have hx := he.2
    unfold centerHi centerLo at hx
    have hy : (92:ℝ) < s := by linarith only [ha.1,hx]
    exact_mod_cast (show 92 < s by exact_mod_cast hy)
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  have hm := automatic_marks hi (by linarith only [ha.1])
  have hn := necessary ht hp hk hi ho hs he hb h₆ hm hq hu hc hh (next:=false) (by simp)

  have hy := half_risk hp (row_code hb h₄ h₆) hs' hn
  have hv := hh.vCell.2
  unfold floorV at hv
  have h₀ : (k:ℝ) ≤ 48 := by exact_mod_cast (show k ≤ 48 by omega)
  exact ⟨by linarith only [hv,h₀],(stride_candidate ht hp hk hi ha ho hq hu hc).2⟩

def halfKey (next : Bool) (s b i j k : ℕ) : Prop :=
  strideKey next s b i j k ∧ (93 ≤ s → next = false → k < 49)

instance (next : Bool) (s b i j k : ℕ) : Decidable (halfKey next s b i j k) := by
  unfold halfKey
  infer_instance

def HalfGrid (p : Parameters) (next : Bool) : Prop :=
  ∀ (s : Fin 124) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 160),
    halfKey next s b i j k → ¬ check p next s b i j k

theorem remaining_iff_half (hp : p.σ=5) : Remaining p next ↔ HalfGrid p next := by
  rw [remaining_iff_stride hp]
  constructor
  · exact fun h s b i j k h₀ => h s b i j k h₀.1
  intro h s b i j k h₀ he
  refine h s b i j k ⟨h₀,?_⟩ he
  intro hs hx
  subst next
  obtain ⟨_,_,hn⟩ := Settle.restore he
  exact half_risk hp (pack h₀.1.1.1.1.1.2.1) hs hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end
