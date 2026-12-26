/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP94Depot048_T
public import WitsBenchmark.V14CP94Depot039
public import WitsBenchmark.BP_V14CP94Depot033_M

@[expose] public section

/- V14NewRapidHighNextBarrier60 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}


private theorem p94_855_ridge60row131 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 152) (_hd : j+10 ≤ i) (_hu : i-j < 79) (_ht : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _ht
  by_cases h175 : i ≤ 175
  · exact smallCap (l:=141) (u:=175) (K:=81) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h195 : i ≤ 195
  · exact smallCap (l:=176) (u:=195) (K:=80) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h204 : i ≤ 204
  · exact smallCap (l:=196) (u:=204) (K:=76) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h208 : i ≤ 208
  · exact smallCap (l:=205) (u:=208) (K:=74) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h209 : i ≤ 209
  · exact smallCap (l:=209) (u:=209) (K:=73) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=210) (u:=210) (K:=73) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_855_ridge60row153 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 153 ≤ j) (hh : j ≤ 159) (_hd : j+10 ≤ i) (_hu : i-j < 79) (_ht : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=64) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _ht
  by_cases h192 : i ≤ 192
  · exact smallCap (l:=163) (u:=192) (K:=86) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h206 : i ≤ 206
  · exact smallCap (l:=193) (u:=206) (K:=84) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=207) (u:=211) (K:=81) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

theorem ridge60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 159) (hd : j+10 ≤ i) (hu : i-j < 79) (ht : spanGap i j < 900)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h152 : j ≤ 152
  · exact p94_855_ridge60row131 hp hc hs (by omega) h152 hd hu ht hn
  exact p94_855_ridge60row153 hp hc hs (by omega) hh hd hu ht hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
end

/- V14NewRapidHighNextFloor60 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
theorem cap60 {K d : ℕ} (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hk : K ≤ k)
    (h₁ : 5100^2 ≤ 250000*K+625*((d+1)*(d+1)))
    (hn : Necessary p false s i j k m L β ξ c y w) : i-j ≤ d := by
  by_contra! hi
  have hd : d+1 ≤ base i j := by unfold base; omega
  have h₂ := Nat.mul_le_mul hd hd
  have hj : 179 ≤ j := by
    by_contra! hj
    have hr := risk_max s j
    have he := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
    have ha : j+1 ≤ 179 := by omega
    have hb := Nat.mul_le_mul ha ha
    omega
  have hk' : FineGate.RayCap.boundary 5100 i j ≤ k := by
    unfold FineGate.RayCap.boundary
    split
    · exact Nat.zero_le _
    rw [pow_two (base i j)]
    omega
  have he : ∀ t : Fin 80, Calc.Ray.stop t ≤ 201 := by decide +kernel
  have hb : Calc.Ray.stop s ≤ 201 := he ⟨s,hu⟩
  have ht := zone2 s hs hu j hj ((Calc.Ray.restrict hp hc hn).trans_le hb)
  have hy := hn.cone
  rw [←cone_cost_mean hp] at hy
  have hx := (full_bill hp (by omega) hc ht (FineGate.RayCap.price hk')).trans_le hy
  linarith only [hx,hn.trial,hn.nonneg]


theorem large60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hu : s < 80) (hj : 131 ≤ j) (hn : Necessary p false s i j k m L β ξ c y w) :
    900 ≤ spanGap i j ∧ j+10 ≤ i ∧ j ≤ 200 ∧ k < 105 ∧
      28275 ≤ Gain.Rapid.radius s j ∧ Gain.Rapid.radius s j ≤ 35000 := by
  have he : ∀ t : Fin 80, Calc.Ray.stop t ≤ 201 := by decide +kernel
  have hb : Calc.Ray.stop s ≤ 201 := he ⟨s,hu⟩
  have hj' := (Calc.Ray.restrict hp hc hn).trans_le hb
  have hg : 900 ≤ spanGap i j := by
    rcases le_or_gt 179 j with hh|hh
    · exact fee60_last hp hc hs hu hh (by omega) hn
    rcases le_or_gt 160 j with ht|ht
    · exact fee60_second hp hc hs hu ht (by omega) hn
    by_contra! hx
    have hd := fee60_first hp hc hs hu hj (by omega) hn
    exact Tight.Window.ridge60 hp hc hs hj (by omega) hd (by unfold spanGap at hx; omega) hx hn
  have hd : j+10 ≤ i := by unfold spanGap at hg; omega
  have hk : k < 105 := by
    by_contra! hk
    have h : i-j ≤ 0 := cap60 hp hc hs hu hk (by decide) hn
    omega
  unfold Gain.Rapid.radius
  omega
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextRisk60 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
private theorem p94_857_band65_10 :
    Gain.Rapid.Band high451 65 28275 35000 250 1250 4230 := by decide +kernel
private theorem p94_857_band65_51 :
    Gain.Rapid.Band high451 65 28275 35000 1275 1950 3376 := by decide +kernel
private theorem p94_857_band80_10 :
    Gain.Rapid.Band high452 80 28275 35000 250 1475 4880 := by decide +kernel
private theorem p94_857_band80_60 :
    Gain.Rapid.Band high452 80 28275 35000 1500 1675 3839 := by decide +kernel

theorem risk60 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 65 := by
  rcases le_or_gt 80 s with hu|hu
  · exact (risk80 hp hc hu hn).trans (by decide)
  by_contra! hk
  obtain ⟨_,hj,_,_,hd,hd',_⟩ := retained hp hc hn (by omega) hk
  obtain ⟨hg,hl,hh,ht,hr,hR⟩ := large60 hp hc hs hu hj hn
  have hi : i ≤ 416 := by omega
  rcases le_or_gt 80 k with he|he
  · have h₁ := hd' he
    by_cases h : i ≤ j+59
    · exact Gain.Rapid.exclude hp high452_ok p94_857_band80_10 hg (by omega) hi hr hR
        (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) he
        (show k ≤ 104 by omega) (by simp) hn
    exact Gain.Rapid.exclude hp high452_ok p94_857_band80_60 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) he
      (show k ≤ 104 by omega) (by simp) hn
  by_cases h : i ≤ j+50
  · exact Gain.Rapid.exclude hp high451_ok p94_857_band65_10 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 79 by omega) (by simp) hn
  exact Gain.Rapid.exclude hp high451_ok p94_857_band65_51 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 79 by omega) (by simp) hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextVal60 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
private def p94_858_offset60_58cut451 : Gain.Quote := {high451 with k := 64}
private theorem p94_858_offset60_58cut451_ok : Gain.Good p94_858_offset60_58cut451 := limit_quote high451_ok (k:=64) (by decide)
private theorem p94_858_offset60_58zone10 : Gain.Rapid.Band p94_858_offset60_58cut451 58 28275 35000 250 950 3789 := by decide +kernel
private theorem p94_858_offset60_58zone39 : Gain.Rapid.Band p94_858_offset60_58cut451 58 28275 35000 975 1475 3173 := by decide +kernel
private theorem p94_858_offset60_58zone60 : Gain.Rapid.Band p94_858_offset60_58cut451 58 28275 35000 1500 1800 2802 := by decide +kernel
private theorem p94_858_offset60_58zone73 : Gain.Rapid.Band p94_858_offset60_58cut451 58 28275 35000 1825 1950 2601 := by decide +kernel
private theorem p94_858_offset60_58zone79 : Gain.Rapid.Band p94_858_offset60_58cut451 58 28275 35000 1975 2025 2514 := by decide +kernel
private theorem p94_858_offset60_58zone82 : Gain.Rapid.Band p94_858_offset60_58cut451 58 28275 35000 2050 2075 2473 := by decide +kernel
private def p94_858_offset60_58cut51 : Gain.Quote := {high51 with k := 64}
private theorem p94_858_offset60_58cut51_ok : Gain.Good p94_858_offset60_58cut51 := limit_quote high51_ok (k:=64) (by decide)
private theorem p94_858_offset60_58zone84 : Gain.Rapid.Band p94_858_offset60_58cut51 58 28275 35000 2100 2675 2446 := by decide +kernel
private def p94_858_offset60_58cut50 : Gain.Quote := {high50 with k := 64}
private theorem p94_858_offset60_58cut50_ok : Gain.Good p94_858_offset60_58cut50 := limit_quote high50_ok (k:=64) (by decide)
private theorem p94_858_offset60_58zone108 : Gain.Rapid.Band p94_858_offset60_58cut50 58 28275 35000 2700 3375 2152 := by decide +kernel

theorem offset60_58 (hp : p.σ=5) (hk : 58 ≤ k) (hu : k < 65)
    (hr : 28275 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 900 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 135)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h38 : i-j ≤ 38
  · have hg : 900 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_858_offset60_58cut451_ok p94_858_offset60_58zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  by_cases h59 : i-j ≤ 59
  · have hg : 900 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_858_offset60_58cut451_ok p94_858_offset60_58zone39 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  by_cases h72 : i-j ≤ 72
  · have hg : 900 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_858_offset60_58cut451_ok p94_858_offset60_58zone60 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  by_cases h78 : i-j ≤ 78
  · have hg : 900 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_858_offset60_58cut451_ok p94_858_offset60_58zone73 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  by_cases h81 : i-j ≤ 81
  · have hg : 900 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_858_offset60_58cut451_ok p94_858_offset60_58zone79 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  by_cases h83 : i-j ≤ 83
  · have hg : 900 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_858_offset60_58cut451_ok p94_858_offset60_58zone82 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  by_cases h107 : i-j ≤ 107
  · have hg : 1000 ≤ spanGap i j := corner (d:=84) (t:=146) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_858_offset60_58cut51_ok p94_858_offset60_58zone84 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 64 by omega) (by simp) hn
  have hg : 1100 ≤ spanGap i j := corner (d:=108) (t:=161) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp p94_858_offset60_58cut50_ok p94_858_offset60_58zone108 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 64 by omega) (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextBelow58 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

theorem front60 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hu : s < 80) (hk : 40 ≤ k)
    (hn : Necessary p false s i j k m L β ξ c y w) : 131 ≤ j := by
  by_contra! hj
  have hr := risk_max s j
  have hv := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have hd : i-j < 101 := by
    by_contra! hh
    have h₀ := Nat.mul_le_mul (show j+1 ≤ 131 by omega) (show j+1 ≤ 131 by omega)
    have h₁ : 101 ≤ base i j := by unfold base; omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    omega
  have hl : 101 ≤ j := by
    by_contra! hh
    have hi := hn.indices.2.1
    exact Tight.Window.begin60 hp hc hs hn.indices.2.2.2.1 (by omega) (by omega) hd hn
  rcases le_or_gt 123 j with hh|hh
  · exact Tight.Window.mid60 hp hc hs hh (by omega)
      (fee60_mid hp hc hs hu hh (by omega) hn) hd hn
  exact Tight.Window.low60 hp hc hs hl (by omega)
    (fee60_low hp hc hs hu hl (by omega) hn) hd hn

theorem below58 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hn : Necessary p false s i j k m L β ξ c y w) : k < 58 := by
  rcases le_or_gt 80 s with hu|hu
  · exact (risk80 hp hc hu hn).trans (by decide)
  by_contra! hk
  have hl := risk60 hp hc hs hn
  have hj := front60 hp hc hs hu (by omega) hn
  obtain ⟨hg,hd,hh,_,hr,hR⟩ := large60 hp hc hs hu hj hn
  have hd' : i-j ≤ 135 := cap60 hp hc hs hu hk (by decide) hn
  exact offset60_58 hp hk hl hr hR (by omega) hg (by omega) hd' hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextMid61 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}


private theorem p94_860_rise960row131 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 141) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 900 ≤ spanGap i j) (_ht : spanGap i j < 960) (_hk : k < 58)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h216 : i ≤ 216
  · exact discard (K:=58) (l:=207) (u:=216) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h218 : i ≤ 218
  · exact discard (K:=58) (l:=217) (u:=218) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h219 : i ≤ 219
  · exact discard (K:=58) (l:=219) (u:=219) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact smallCap (l:=220) (u:=220) (K:=57) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_860_rise960row142 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 142 ≤ j) (hh : j ≤ 154) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 900 ≤ spanGap i j) (_ht : spanGap i j < 960) (_hk : k < 58)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=61) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h218 : i ≤ 218
  · exact discard (K:=58) (l:=209) (u:=218) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h221 : i ≤ 221
  · exact discard (K:=58) (l:=219) (u:=221) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=58) (l:=222) (u:=222) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_860_rise960row155 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 155 ≤ j) (hh : j ≤ 175) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 900 ≤ spanGap i j) (_ht : spanGap i j < 960) (_hk : k < 58)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=65) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h222 : i ≤ 222
  · exact discard (K:=58) (l:=212) (u:=222) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h225 : i ≤ 225
  · exact discard (K:=58) (l:=223) (u:=225) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h226 : i ≤ 226
  · exact discard (K:=58) (l:=226) (u:=226) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=58) (l:=227) (u:=227) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_860_rise960row176 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 176 ≤ j) (hh : j ≤ 200) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 900 ≤ spanGap i j) (_ht : spanGap i j < 960) (_hk : k < 58)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=71) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h228 : i ≤ 228
  · exact discard (K:=58) (l:=216) (u:=228) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=58) (l:=229) (u:=232) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

theorem rise960 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 200) (hd : j+10 ≤ i) (hu : i-j < 126) (hg : 900 ≤ spanGap i j) (ht : spanGap i j < 960) (hk : k < 58)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h141 : j ≤ 141
  · exact p94_860_rise960row131 hp hc hs (by omega) h141 hd hu hg ht hk hn
  by_cases h154 : j ≤ 154
  · exact p94_860_rise960row142 hp hc hs (by omega) h154 hd hu hg ht hk hn
  by_cases h175 : j ≤ 175
  · exact p94_860_rise960row155 hp hc hs (by omega) h175 hd hu hg ht hk hn
  exact p94_860_rise960row176 hp hc hs (by omega) hh hd hu hg ht hk hn

private theorem p94_860_rise980row131 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 138) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 960 ≤ spanGap i j) (_ht : spanGap i j < 980) (_hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h221 : i ≤ 221
  · exact smallCap (l:=219) (u:=221) (K:=54) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h222 : i ≤ 222
  · exact smallCap (l:=222) (u:=222) (K:=53) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=223) (u:=223) (K:=53) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_860_rise980row139 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 139 ≤ j) (hh : j ≤ 144) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 960 ≤ spanGap i j) (_ht : spanGap i j < 980) (_hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=60) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h223 : i ≤ 223
  · exact discard (K:=55) (l:=220) (u:=223) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=55) (l:=224) (u:=224) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_860_rise980row145 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 145 ≤ j) (hh : j ≤ 154) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 960 ≤ spanGap i j) (_ht : spanGap i j < 980) (_hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=62) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h225 : i ≤ 225
  · exact discard (K:=55) (l:=222) (u:=225) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=55) (l:=226) (u:=226) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_860_rise980row155 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 155 ≤ j) (hh : j ≤ 169) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 960 ≤ spanGap i j) (_ht : spanGap i j < 980) (_hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=65) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h227 : i ≤ 227
  · exact discard (K:=55) (l:=224) (u:=227) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h228 : i ≤ 228
  · exact discard (K:=55) (l:=228) (u:=228) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=55) (l:=229) (u:=229) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_860_rise980row170 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 170 ≤ j) (hh : j ≤ 189) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 960 ≤ spanGap i j) (_ht : spanGap i j < 980) (_hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=69) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h231 : i ≤ 231
  · exact discard (K:=55) (l:=227) (u:=231) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h232 : i ≤ 232
  · exact discard (K:=55) (l:=232) (u:=232) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=55) (l:=233) (u:=233) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_860_rise980row190 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 190 ≤ j) (hh : j ≤ 200) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 960 ≤ spanGap i j) (_ht : spanGap i j < 980) (_hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=75) (n:=3) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  exact discard (K:=55) (l:=231) (u:=236) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

theorem rise980 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 200) (hd : j+10 ≤ i) (hu : i-j < 126) (hg : 960 ≤ spanGap i j) (ht : spanGap i j < 980) (hk : k < 55)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h138 : j ≤ 138
  · exact p94_860_rise980row131 hp hc hs (by omega) h138 hd hu hg ht hk hn
  by_cases h144 : j ≤ 144
  · exact p94_860_rise980row139 hp hc hs (by omega) h144 hd hu hg ht hk hn
  by_cases h154 : j ≤ 154
  · exact p94_860_rise980row145 hp hc hs (by omega) h154 hd hu hg ht hk hn
  by_cases h169 : j ≤ 169
  · exact p94_860_rise980row155 hp hc hs (by omega) h169 hd hu hg ht hk hn
  by_cases h189 : j ≤ 189
  · exact p94_860_rise980row170 hp hc hs (by omega) h189 hd hu hg ht hk hn
  exact p94_860_rise980row190 hp hc hs (by omega) hh hd hu hg ht hk hn

private theorem p94_860_rise1000row131 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 134) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=58) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h225 : i ≤ 225
  · exact smallCap (l:=223) (u:=225) (K:=48) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=226) (u:=226) (K:=47) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_860_rise1000row135 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 135 ≤ j) (hh : j ≤ 136) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=59) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h226 : i ≤ 226
  · exact smallCap (l:=224) (u:=226) (K:=50) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=227) (u:=227) (K:=49) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_860_rise1000row137 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 137 ≤ j) (hh : j ≤ 139) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=60) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h226 : i ≤ 226
  · exact discard (K:=51) (l:=224) (u:=226) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=51) (l:=227) (u:=227) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_860_rise1000row140 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 140 ≤ j) (hh : j ≤ 144) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=61) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h227 : i ≤ 227
  · exact discard (K:=51) (l:=225) (u:=227) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=51) (l:=228) (u:=228) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_860_rise1000row145 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 145 ≤ j) (hh : j ≤ 149) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=62) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h228 : i ≤ 228
  · exact discard (K:=51) (l:=226) (u:=228) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=51) (l:=229) (u:=229) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_860_rise1000row150 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 150 ≤ j) (hh : j ≤ 159) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=64) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h230 : i ≤ 230
  · exact discard (K:=51) (l:=227) (u:=230) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=51) (l:=231) (u:=231) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_860_rise1000row160 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 160 ≤ j) (hh : j ≤ 169) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=66) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h232 : i ≤ 232
  · exact discard (K:=51) (l:=229) (u:=232) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=51) (l:=233) (u:=233) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_860_rise1000row170 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 170 ≤ j) (hh : j ≤ 184) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=69) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h234 : i ≤ 234
  · exact discard (K:=51) (l:=231) (u:=234) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h235 : i ≤ 235
  · exact discard (K:=51) (l:=235) (u:=235) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=51) (l:=236) (u:=236) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_860_rise1000row185 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 185 ≤ j) (hh : j ≤ 200) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_hg : 980 ≤ spanGap i j) (_ht : spanGap i j < 1000) (_hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=74) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h239 : i ≤ 239
  · exact discard (K:=51) (l:=234) (u:=239) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=51) (l:=240) (u:=240) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

theorem rise1000 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 200) (hd : j+10 ≤ i) (hu : i-j < 126) (hg : 980 ≤ spanGap i j) (ht : spanGap i j < 1000) (hk : k < 51)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h134 : j ≤ 134
  · exact p94_860_rise1000row131 hp hc hs (by omega) h134 hd hu hg ht hk hn
  by_cases h136 : j ≤ 136
  · exact p94_860_rise1000row135 hp hc hs (by omega) h136 hd hu hg ht hk hn
  by_cases h139 : j ≤ 139
  · exact p94_860_rise1000row137 hp hc hs (by omega) h139 hd hu hg ht hk hn
  by_cases h144 : j ≤ 144
  · exact p94_860_rise1000row140 hp hc hs (by omega) h144 hd hu hg ht hk hn
  by_cases h149 : j ≤ 149
  · exact p94_860_rise1000row145 hp hc hs (by omega) h149 hd hu hg ht hk hn
  by_cases h159 : j ≤ 159
  · exact p94_860_rise1000row150 hp hc hs (by omega) h159 hd hu hg ht hk hn
  by_cases h169 : j ≤ 169
  · exact p94_860_rise1000row160 hp hc hs (by omega) h169 hd hu hg ht hk hn
  by_cases h184 : j ≤ 184
  · exact p94_860_rise1000row170 hp hc hs (by omega) h184 hd hu hg ht hk hn
  exact p94_860_rise1000row185 hp hc hs (by omega) hh hd hu hg ht hk hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
end

/- V14NewRapidHigh980Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High980
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_866_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High980
end

/- V14NewRapidHigh980 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_867_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high980 : Quote := ⟨48,57,40,876220343501203712,364613080450569018,734,349,78,82473464912770514944⟩
theorem high980_ok : Good high980 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_867_use_entries (q:=high980) (h:=690) (by decide +kernel) Acc.High980.trialOK_here Acc.High980.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewRapidHigh981Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High981
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_873_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High981
end

/- V14NewRapidHigh981 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_874_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high981 : Quote := ⟨49,54,40,876220343501203712,309842887970644909,731,339,78,64230399056680034304⟩
theorem high981_ok : Good high981 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_874_use_entries (q:=high981) (h:=690) (by decide +kernel) Acc.High981.trialOK_here Acc.High981.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewRapidHigh982Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High982
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_880_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High982
end

/- V14NewRapidHigh982 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_881_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high982 : Quote := ⟨50,49,35,991512493961888384,303917390204300530,704,357,72,100733317519483305984⟩
theorem high982_ok : Good high982 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_881_use_entries (q:=high982) (h:=660) (by decide +kernel) Acc.High982.trialOK_here Acc.High982.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end
