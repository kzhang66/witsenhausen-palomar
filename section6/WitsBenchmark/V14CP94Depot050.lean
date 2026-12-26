/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP94Depot048_T
public import WitsBenchmark.V14CP94Depot030
public import WitsBenchmark.V14CP94Depot049_T
public import WitsBenchmark.V14CP94Depot038
public import WitsBenchmark.V14CP94Depot025_T
public import WitsBenchmark.V14CP94Depot024_T

@[expose] public section

/- V14NewRapidHighNextVal61 -/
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
private theorem p94_882_offset60_55zone10 : Gain.Rapid.Band high980 55 28275 35000 250 1700 3567 := by decide +kernel
private theorem p94_882_offset60_55zone69 : Gain.Rapid.Band high980 55 28275 35000 1725 2650 2456 := by decide +kernel
private def p94_882_offset60_55cut500 : Gain.Quote := {high500 with k := 57}
private theorem p94_882_offset60_55cut500_ok : Gain.Good p94_882_offset60_55cut500 := limit_quote high500_ok (k:=57) (by decide)
private theorem p94_882_offset60_55zone107 : Gain.Rapid.Band p94_882_offset60_55cut500 55 28275 35000 2675 3275 1979 := by decide +kernel
private def p94_882_offset60_55cut600 : Gain.Quote := {high600 with k := 57}
private theorem p94_882_offset60_55cut600_ok : Gain.Good p94_882_offset60_55cut600 := limit_quote high600_ok (k:=57) (by decide)
private theorem p94_882_offset60_55zone132 : Gain.Rapid.Band p94_882_offset60_55cut600 55 28275 35000 3300 3500 1739 := by decide +kernel

theorem offset60_55 (hp : p.σ=5) (hk : 55 ≤ k) (hu : k < 58)
    (hr : 28275 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 960 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 140)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h68 : i-j ≤ 68
  · have hg : 960 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high980_ok p94_882_offset60_55zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 57 by omega) (by simp) hn
  by_cases h106 : i-j ≤ 106
  · have hg : 960 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high980_ok p94_882_offset60_55zone69 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 57 by omega) (by simp) hn
  by_cases h131 : i-j ≤ 131
  · have hg : 1000 ≤ spanGap i j := corner (d:=107) (t:=157) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_882_offset60_55cut500_ok p94_882_offset60_55zone107 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 57 by omega) (by simp) hn
  have hg : 1200 ≤ spanGap i j := corner (d:=132) (t:=174) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp p94_882_offset60_55cut600_ok p94_882_offset60_55zone132 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 57 by omega) (by simp) hn

private theorem p94_882_offset60_51zone10 : Gain.Rapid.Band high981 51 28275 35000 250 1525 3467 := by decide +kernel
private theorem p94_882_offset60_51zone62 : Gain.Rapid.Band high981 51 28275 35000 1550 2375 2470 := by decide +kernel
private theorem p94_882_offset60_51zone96 : Gain.Rapid.Band high981 51 28275 35000 2400 2750 2018 := by decide +kernel
private def p94_882_offset60_51cut500 : Gain.Quote := {high500 with k := 54}
private theorem p94_882_offset60_51cut500_ok : Gain.Good p94_882_offset60_51cut500 := limit_quote high500_ok (k:=54) (by decide)
private theorem p94_882_offset60_51zone111 : Gain.Rapid.Band p94_882_offset60_51cut500 51 28275 35000 2775 2925 1857 := by decide +kernel
private def p94_882_offset60_51cut600 : Gain.Quote := {high600 with k := 54}
private theorem p94_882_offset60_51cut600_ok : Gain.Good p94_882_offset60_51cut600 := limit_quote high600_ok (k:=54) (by decide)
private theorem p94_882_offset60_51zone118 : Gain.Rapid.Band p94_882_offset60_51cut600 51 28275 35000 2950 3625 1789 := by decide +kernel

theorem offset60_51 (hp : p.σ=5) (hk : 51 ≤ k) (hu : k < 55)
    (hr : 28275 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 980 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 145)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h61 : i-j ≤ 61
  · have hg : 980 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high981_ok p94_882_offset60_51zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 54 by omega) (by simp) hn
  by_cases h95 : i-j ≤ 95
  · have hg : 980 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high981_ok p94_882_offset60_51zone62 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 54 by omega) (by simp) hn
  by_cases h110 : i-j ≤ 110
  · have hg : 980 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high981_ok p94_882_offset60_51zone96 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 54 by omega) (by simp) hn
  by_cases h117 : i-j ≤ 117
  · have hg : 1000 ≤ spanGap i j := corner (d:=111) (t:=154) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_882_offset60_51cut500_ok p94_882_offset60_51zone111 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 54 by omega) (by simp) hn
  have hg : 1200 ≤ spanGap i j := corner (d:=118) (t:=159) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp p94_882_offset60_51cut600_ok p94_882_offset60_51zone118 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 54 by omega) (by simp) hn

private def p94_882_offset60_50cut981 : Gain.Quote := {high981 with k := 50}
private theorem p94_882_offset60_50cut981_ok : Gain.Good p94_882_offset60_50cut981 := limit_quote high981_ok (k:=50) (by decide)
private theorem p94_882_offset60_50zone10 : Gain.Rapid.Band p94_882_offset60_50cut981 50 28275 35000 250 1525 3330 := by decide +kernel
private theorem p94_882_offset60_50zone62 : Gain.Rapid.Band p94_882_offset60_50cut981 50 28275 35000 1550 2375 2343 := by decide +kernel
private theorem p94_882_offset60_50zone96 : Gain.Rapid.Band p94_882_offset60_50cut981 50 28275 35000 2400 2750 1903 := by decide +kernel
private def p94_882_offset60_50cut500 : Gain.Quote := {high500 with k := 50}
private theorem p94_882_offset60_50cut500_ok : Gain.Good p94_882_offset60_50cut500 := limit_quote high500_ok (k:=50) (by decide)
private theorem p94_882_offset60_50zone111 : Gain.Rapid.Band p94_882_offset60_50cut500 50 28275 35000 2775 2925 1748 := by decide +kernel
private def p94_882_offset60_50cut600 : Gain.Quote := {high600 with k := 50}
private theorem p94_882_offset60_50cut600_ok : Gain.Good p94_882_offset60_50cut600 := limit_quote high600_ok (k:=50) (by decide)
private theorem p94_882_offset60_50zone118 : Gain.Rapid.Band p94_882_offset60_50cut600 50 28275 35000 2950 3675 1682 := by decide +kernel

theorem offset60_50 (hp : p.σ=5) (hk : 50 ≤ k) (hu : k < 51)
    (hr : 28275 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1000 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 147)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h61 : i-j ≤ 61
  · have hg : 980 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_882_offset60_50cut981_ok p94_882_offset60_50zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 50 by omega) (by simp) hn
  by_cases h95 : i-j ≤ 95
  · have hg : 980 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_882_offset60_50cut981_ok p94_882_offset60_50zone62 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 50 by omega) (by simp) hn
  by_cases h110 : i-j ≤ 110
  · have hg : 980 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_882_offset60_50cut981_ok p94_882_offset60_50zone96 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 50 by omega) (by simp) hn
  by_cases h117 : i-j ≤ 117
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_882_offset60_50cut500_ok p94_882_offset60_50zone111 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 50 by omega) (by simp) hn
  have hg : 1200 ≤ spanGap i j := corner (d:=118) (t:=158) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp p94_882_offset60_50cut600_ok p94_882_offset60_50zone118 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 50 by omega) (by simp) hn

private theorem p94_882_offset60_48zone10 : Gain.Rapid.Band high982 48 28275 35000 250 1425 3295 := by decide +kernel
private theorem p94_882_offset60_48zone58 : Gain.Rapid.Band high982 48 28275 35000 1450 2350 2372 := by decide +kernel
private theorem p94_882_offset60_48zone95 : Gain.Rapid.Band high982 48 28275 35000 2375 2825 1885 := by decide +kernel
private theorem p94_882_offset60_48zone114 : Gain.Rapid.Band high982 48 28275 35000 2850 3000 1692 := by decide +kernel
private def p94_882_offset60_48cut600 : Gain.Quote := {high600 with k := 49}
private theorem p94_882_offset60_48cut600_ok : Gain.Good p94_882_offset60_48cut600 := limit_quote high600_ok (k:=49) (by decide)
private theorem p94_882_offset60_48zone121 : Gain.Rapid.Band p94_882_offset60_48cut600 48 28275 35000 3025 3725 1629 := by decide +kernel

theorem offset60_48 (hp : p.σ=5) (hk : 48 ≤ k) (hu : k < 50)
    (hr : 28275 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1000 ≤ spanGap i j) (hd : 10 ≤ i-j) (hd' : i-j ≤ 149)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h57 : i-j ≤ 57
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high982_ok p94_882_offset60_48zone10 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 49 by omega) (by simp) hn
  by_cases h94 : i-j ≤ 94
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high982_ok p94_882_offset60_48zone58 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 49 by omega) (by simp) hn
  by_cases h113 : i-j ≤ 113
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high982_ok p94_882_offset60_48zone95 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 49 by omega) (by simp) hn
  by_cases h120 : i-j ≤ 120
  · have hg : 1000 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp high982_ok p94_882_offset60_48zone114 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 49 by omega) (by simp) hn
  have hg : 1200 ≤ spanGap i j := corner (d:=121) (t:=158) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp p94_882_offset60_48cut600_ok p94_882_offset60_48zone121 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 49 by omega) (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextBelow48 -/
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

theorem below48 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 60 ≤ s) (hn : Necessary p false s i j k m L β ξ c y w) : k < 48 := by
  rcases le_or_gt 80 s with hu|hu
  · exact (risk80 hp hc hu hn).trans (by decide)
  by_contra! hk
  have hl := below58 hp hc hs hn
  have hj := front60 hp hc hs hu (by omega) hn
  obtain ⟨g900,hd,hh,_,hr,hR⟩ := large60 hp hc hs hu hj hn
  have g960 : 960 ≤ spanGap i j := by
    by_contra! hx
    exact Tight.Window.rise960 hp hc hs hj hh hd (by unfold spanGap at hx; omega)
      g900 hx (by omega) hn
  rcases le_or_gt 55 k with h55|h55
  · have hu' : i-j ≤ 140 := cap60 hp hc hs hu h55 (by decide) hn
    exact offset60_55 hp h55 (by omega) hr hR (by omega) g960 (by omega) hu' hn
  have g980 : 980 ≤ spanGap i j := by
    by_contra! hx
    exact Tight.Window.rise980 hp hc hs hj hh hd (by unfold spanGap at hx; omega)
      g960 hx (by omega) hn
  rcases le_or_gt 51 k with h51|h51
  · have hu' : i-j ≤ 145 := cap60 hp hc hs hu h51 (by decide) hn
    exact offset60_51 hp h51 (by omega) hr hR (by omega) g980 (by omega) hu' hn
  have g1000 : 1000 ≤ spanGap i j := by
    by_contra! hx
    exact Tight.Window.rise1000 hp hc hs hj hh hd (by unfold spanGap at hx; omega)
      g980 hx (by omega) hn
  rcases le_or_gt 50 k with h50|h50
  · have hu' : i-j ≤ 147 := cap60 hp hc hs hu h50 (by decide) hn
    exact offset60_50 hp h50 (by omega) hr hR (by omega) g1000 (by omega) hu' hn
  have hu' : i-j ≤ 149 := cap60 hp hc hs hu hk (by decide) hn
  exact offset60_48 hp hk (by omega) hr hR (by omega) g1000 (by omega) hu' hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextGeometry75 -/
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

theorem front75 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : 101 ≤ j := by
  by_contra! hj
  exact Tight.Window.entry75 hp hc hs hn.indices.2.2.2.1 (by omega) hn

theorem geometry75 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 75 ≤ s) (hu : s < 80) (hd : i-j < 126)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    123 ≤ j ∧ j ≤ 200 ∧ 1000 ≤ spanGap i j := by
  have h₀ : 60 ≤ s := by omega
  have hj := front75 hp hc hs hn
  have hk := below48 hp hc h₀ hn
  have hf : 123 ≤ j := by
    by_contra! hl
    exact Tight.Window.rear75 hp hc hs hj (by omega)
      (fee60_low hp hc h₀ hu hj (by omega) hn) hd hn
  rcases le_or_gt 131 j with ht|ht
  · obtain ⟨g900,hl,hh,_⟩ := large60 hp hc h₀ hu ht hn
    have g960 : 960 ≤ spanGap i j := by
      by_contra! hx
      exact Tight.Window.rise960 hp hc h₀ ht hh hl hd g900 hx (by omega) hn
    have g980 : 980 ≤ spanGap i j := by
      by_contra! hx
      exact Tight.Window.rise980 hp hc h₀ ht hh hl hd g960 hx (by omega) hn
    have g1000 : 1000 ≤ spanGap i j := by
      by_contra! hx
      exact Tight.Window.rise1000 hp hc h₀ ht hh hl hd g980 hx (by omega) hn

    exact ⟨hf,hh,g1000⟩
  refine ⟨hf,by omega,?_⟩
  by_contra! hx
  exact Tight.Window.center75 hp hc hs hf (by omega)
    (fee60_mid hp hc h₀ hu hf (by omega) hn) hd hx hk hn

theorem stride75 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+76 ≤ i := by
  rcases le_or_gt 80 s with hu|hu
  · exact stride80 hp hc hu hn
  by_contra! hd
  obtain ⟨_,hj',hg⟩ := geometry75 hp hc hs hu (by omega) hn
  have ht : 157 ≤ j := by unfold spanGap at hg; omega
  have hd₀ : j+37 ≤ i := by unfold spanGap at hg; omega
  have hk := below48 hp hc (by omega) hn
  have hh := small_price hn.gate (by omega) hd (by omega)
  exact Tight.Window.speed75 hp hc hs ht hh hd₀ (by omega) hg hk hn

theorem large75 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 75 ≤ s) (hu : s < 80) (hk : 27 ≤ k)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    123 ≤ j ∧ j ≤ 200 ∧ 1000 ≤ spanGap i j := by
  rcases le_or_gt 126 (i-j) with hd|hd
  · have he : ∀ t : Fin 80, Calc.Ray.stop t ≤ 201 := by decide +kernel
    have hb : Calc.Ray.stop s ≤ 201 := he ⟨s,hu⟩
    have hj' := (Calc.Ray.restrict hp hc hn).trans_le hb
    have hj : 133 ≤ j := by
      by_contra! hj
      have hl := Nat.mul_le_mul (show j+1 ≤ 133 by omega) (show j+1 ≤ 133 by omega)
      have hd' : 126 ≤ base i j := by unfold base;omega
      have hh := Nat.mul_le_mul hd' hd'
      have hr := risk_max s j
      have hx := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
      omega
    unfold spanGap
    omega
  exact geometry75 hp hc hs hu hd hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextTest76 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}


private theorem p94_885_raise1100row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 132) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1080 ≤ spanGap i j) (_ht : spanGap i j < 1100) (_hk : k < 37)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=64) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h242 : i ≤ 242
  · exact discard (K:=37) (l:=241) (u:=242) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h243 : i ≤ 243
  · exact smallCap (l:=243) (u:=243) (K:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h244 : i ≤ 244
  · exact smallCap (l:=244) (u:=244) (K:=35) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h245 : i ≤ 245
  · exact smallCap (l:=245) (u:=245) (K:=35) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=246) (u:=246) (K:=34) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_885_raise1100row133 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 133 ≤ j) (hh : j ≤ 134) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1080 ≤ spanGap i j) (_ht : spanGap i j < 1100) (_hk : k < 37)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=67) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  exact discard (K:=37) (l:=243) (u:=246) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_885_raise1100row135 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 135 ≤ j) (hh : j ≤ 139) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1080 ≤ spanGap i j) (_ht : spanGap i j < 1100) (_hk : k < 37)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=68) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  exact discard (K:=37) (l:=244) (u:=247) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_885_raise1100row140 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 140 ≤ j) (hh : j ≤ 144) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1080 ≤ spanGap i j) (_ht : spanGap i j < 1100) (_hk : k < 37)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=70) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h247 : i ≤ 247
  · exact discard (K:=37) (l:=245) (u:=247) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=37) (l:=248) (u:=248) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_885_raise1100row145 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 145 ≤ j) (hh : j ≤ 154) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1080 ≤ spanGap i j) (_ht : spanGap i j < 1100) (_hk : k < 37)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=71) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h249 : i ≤ 249
  · exact discard (K:=37) (l:=246) (u:=249) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=37) (l:=250) (u:=250) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_885_raise1100row155 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 155 ≤ j) (hh : j ≤ 169) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1080 ≤ spanGap i j) (_ht : spanGap i j < 1100) (_hk : k < 37)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=75) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h252 : i ≤ 252
  · exact discard (K:=37) (l:=248) (u:=252) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=37) (l:=253) (u:=253) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_885_raise1100row170 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 170 ≤ j) (hh : j ≤ 180) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1080 ≤ spanGap i j) (_ht : spanGap i j < 1100) (_hk : k < 37)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=79) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  exact discard (K:=37) (l:=251) (u:=256) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

theorem raise1100 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 180) (hd : j+76 ≤ i) (hu : i-j < 126) (hg : 1080 ≤ spanGap i j) (ht : spanGap i j < 1100) (hk : k < 37)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h132 : j ≤ 132
  · exact p94_885_raise1100row123 hp hc hs (by omega) h132 hd hu hg ht hk hn
  by_cases h134 : j ≤ 134
  · exact p94_885_raise1100row133 hp hc hs (by omega) h134 hd hu hg ht hk hn
  by_cases h139 : j ≤ 139
  · exact p94_885_raise1100row135 hp hc hs (by omega) h139 hd hu hg ht hk hn
  by_cases h144 : j ≤ 144
  · exact p94_885_raise1100row140 hp hc hs (by omega) h144 hd hu hg ht hk hn
  by_cases h154 : j ≤ 154
  · exact p94_885_raise1100row145 hp hc hs (by omega) h154 hd hu hg ht hk hn
  by_cases h169 : j ≤ 169
  · exact p94_885_raise1100row155 hp hc hs (by omega) h169 hd hu hg ht hk hn
  exact p94_885_raise1100row170 hp hc hs (by omega) hh hd hu hg ht hk hn

private theorem p94_885_raise1120row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 130) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1100 ≤ spanGap i j) (_ht : spanGap i j < 1120) (_hk : k < 32)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=64) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h247 : i ≤ 247
  · exact discard (K:=32) (l:=245) (u:=247) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h248 : i ≤ 248
  · exact smallCap (l:=248) (u:=248) (K:=31) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h249 : i ≤ 249
  · exact smallCap (l:=249) (u:=249) (K:=30) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=250) (u:=250) (K:=29) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_885_raise1120row131 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 134) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1100 ≤ spanGap i j) (_ht : spanGap i j < 1120) (_hk : k < 32)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=67) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h249 : i ≤ 249
  · exact discard (K:=32) (l:=247) (u:=249) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=32) (l:=250) (u:=250) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_885_raise1120row135 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 135 ≤ j) (hh : j ≤ 144) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1100 ≤ spanGap i j) (_ht : spanGap i j < 1120) (_hk : k < 32)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=68) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h251 : i ≤ 251
  · exact discard (K:=32) (l:=248) (u:=251) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=32) (l:=252) (u:=252) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_885_raise1120row145 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 145 ≤ j) (hh : j ≤ 154) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1100 ≤ spanGap i j) (_ht : spanGap i j < 1120) (_hk : k < 32)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=71) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h253 : i ≤ 253
  · exact discard (K:=32) (l:=250) (u:=253) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=32) (l:=254) (u:=254) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_885_raise1120row155 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 155 ≤ j) (hh : j ≤ 169) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1100 ≤ spanGap i j) (_ht : spanGap i j < 1120) (_hk : k < 32)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=75) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h256 : i ≤ 256
  · exact discard (K:=32) (l:=252) (u:=256) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=32) (l:=257) (u:=257) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_885_raise1120row170 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 170 ≤ j) (hh : j ≤ 185) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1100 ≤ spanGap i j) (_ht : spanGap i j < 1120) (_hk : k < 32)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=79) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h260 : i ≤ 260
  · exact discard (K:=32) (l:=255) (u:=260) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=32) (l:=261) (u:=261) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

theorem raise1120 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 185) (hd : j+76 ≤ i) (hu : i-j < 126) (hg : 1100 ≤ spanGap i j) (ht : spanGap i j < 1120) (hk : k < 32)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h130 : j ≤ 130
  · exact p94_885_raise1120row123 hp hc hs (by omega) h130 hd hu hg ht hk hn
  by_cases h134 : j ≤ 134
  · exact p94_885_raise1120row131 hp hc hs (by omega) h134 hd hu hg ht hk hn
  by_cases h144 : j ≤ 144
  · exact p94_885_raise1120row135 hp hc hs (by omega) h144 hd hu hg ht hk hn
  by_cases h154 : j ≤ 154
  · exact p94_885_raise1120row145 hp hc hs (by omega) h154 hd hu hg ht hk hn
  by_cases h169 : j ≤ 169
  · exact p94_885_raise1120row155 hp hc hs (by omega) h169 hd hu hg ht hk hn
  exact p94_885_raise1120row170 hp hc hs (by omega) hh hd hu hg ht hk hn

private theorem p94_885_raise1140row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 129) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1120 ≤ spanGap i j) (_ht : spanGap i j < 1140) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=64) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h250 : i ≤ 250
  · exact discard (K:=29) (l:=249) (u:=250) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h251 : i ≤ 251
  · exact smallCap (l:=251) (u:=251) (K:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h252 : i ≤ 252
  · exact smallCap (l:=252) (u:=252) (K:=27) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=253) (u:=253) (K:=26) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_885_raise1140row130 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 130 ≤ j) (hh : j ≤ 131) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1120 ≤ spanGap i j) (_ht : spanGap i j < 1140) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=66) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h252 : i ≤ 252
  · exact discard (K:=29) (l:=251) (u:=252) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  by_cases h253 : i ≤ 253
  · exact discard (K:=29) (l:=253) (u:=253) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact smallCap (l:=254) (u:=254) (K:=28) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_885_raise1140row132 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 132 ≤ j) (hh : j ≤ 134) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1120 ≤ spanGap i j) (_ht : spanGap i j < 1140) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=67) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h253 : i ≤ 253
  · exact discard (K:=29) (l:=251) (u:=253) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=29) (l:=254) (u:=254) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_885_raise1140row135 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 135 ≤ j) (hh : j ≤ 139) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1120 ≤ spanGap i j) (_ht : spanGap i j < 1140) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=68) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h254 : i ≤ 254
  · exact discard (K:=29) (l:=252) (u:=254) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=29) (l:=255) (u:=255) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_885_raise1140row140 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 140 ≤ j) (hh : j ≤ 144) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1120 ≤ spanGap i j) (_ht : spanGap i j < 1140) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=70) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h255 : i ≤ 255
  · exact discard (K:=29) (l:=253) (u:=255) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=29) (l:=256) (u:=256) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_885_raise1140row145 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 145 ≤ j) (hh : j ≤ 151) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1120 ≤ spanGap i j) (_ht : spanGap i j < 1140) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=71) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h257 : i ≤ 257
  · exact discard (K:=29) (l:=254) (u:=257) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=29) (l:=258) (u:=258) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_885_raise1140row152 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 152 ≤ j) (hh : j ≤ 159) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1120 ≤ spanGap i j) (_ht : spanGap i j < 1140) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=74) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h258 : i ≤ 258
  · exact discard (K:=29) (l:=255) (u:=258) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=29) (l:=259) (u:=259) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_885_raise1140row160 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 160 ≤ j) (hh : j ≤ 174) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1120 ≤ spanGap i j) (_ht : spanGap i j < 1140) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=76) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h261 : i ≤ 261
  · exact discard (K:=29) (l:=257) (u:=261) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=29) (l:=262) (u:=262) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

private theorem p94_885_raise1140row175 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 175 ≤ j) (hh : j ≤ 190) (_hd : j+76 ≤ i) (_hu : i-j < 126) (_hg : 1120 ≤ spanGap i j) (_ht : spanGap i j < 1140) (_hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=81) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  unfold spanGap at _hg
  unfold spanGap at _ht
  by_cases h265 : i ≤ 265
  · exact discard (K:=29) (l:=260) (u:=265) (by decide) (by omega) (by omega)
      hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)
  exact discard (K:=29) (l:=266) (u:=266) (by decide) (by omega) (by omega)
    hw hm (by decide) hh (by decide +kernel) _hk (fromCell hn)

theorem raise1140 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 190) (hd : j+76 ≤ i) (hu : i-j < 126) (hg : 1120 ≤ spanGap i j) (ht : spanGap i j < 1140) (hk : k < 29)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h129 : j ≤ 129
  · exact p94_885_raise1140row123 hp hc hs (by omega) h129 hd hu hg ht hk hn
  by_cases h131 : j ≤ 131
  · exact p94_885_raise1140row130 hp hc hs (by omega) h131 hd hu hg ht hk hn
  by_cases h134 : j ≤ 134
  · exact p94_885_raise1140row132 hp hc hs (by omega) h134 hd hu hg ht hk hn
  by_cases h139 : j ≤ 139
  · exact p94_885_raise1140row135 hp hc hs (by omega) h139 hd hu hg ht hk hn
  by_cases h144 : j ≤ 144
  · exact p94_885_raise1140row140 hp hc hs (by omega) h144 hd hu hg ht hk hn
  by_cases h151 : j ≤ 151
  · exact p94_885_raise1140row145 hp hc hs (by omega) h151 hd hu hg ht hk hn
  by_cases h159 : j ≤ 159
  · exact p94_885_raise1140row152 hp hc hs (by omega) h159 hd hu hg ht hk hn
  by_cases h174 : j ≤ 174
  · exact p94_885_raise1140row160 hp hc hs (by omega) h174 hd hu hg ht hk hn
  exact p94_885_raise1140row175 hp hc hs (by omega) hh hd hu hg ht hk hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
end

/- V14NewRapidHighNextVal70 -/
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
private def p94_886_paidEntry84 : Gain.Early.Band := ⟨84,35,4000,4000,24080001⟩
private theorem p94_886_paidEntry84_ok : Gain.Early.Paid p94_886_paidEntry84 := by decide +kernel
private def p94_886_paidEntry103 : Gain.Early.Band := ⟨105,35,5525,2896,62927⟩
private theorem p94_886_paidEntry103_ok : Gain.Early.Paid p94_886_paidEntry103 := by decide +kernel
private def p94_886_paidEntry107 : Gain.Early.Band := ⟨130,35,6700,2389,228716⟩
private theorem p94_886_paidEntry107_ok : Gain.Early.Paid p94_886_paidEntry107 := by decide +kernel
private def p94_886_paidEntry108 : Gain.Early.Band := ⟨140,35,6950,2303,257140⟩
private theorem p94_886_paidEntry108_ok : Gain.Early.Paid p94_886_paidEntry108 := by decide +kernel
private def p94_886_paidEntry113 : Gain.Early.Band := ⟨91,32,4875,3283,0⟩
private theorem p94_886_paidEntry113_ok : Gain.Early.Paid p94_886_paidEntry113 := by decide +kernel
private def p94_886_paidEntry114 : Gain.Early.Band := ⟨100,32,5800,2759,0⟩
private theorem p94_886_paidEntry114_ok : Gain.Early.Paid p94_886_paidEntry114 := by decide +kernel
private def p94_886_paidEntry116 : Gain.Early.Band := ⟨120,32,6475,2472,0⟩
private theorem p94_886_paidEntry116_ok : Gain.Early.Paid p94_886_paidEntry116 := by decide +kernel
private def p94_886_paidEntry117 : Gain.Early.Band := ⟨130,32,6725,2380,0⟩
private theorem p94_886_paidEntry117_ok : Gain.Early.Paid p94_886_paidEntry117 := by decide +kernel
private def p94_886_paidEntry118 : Gain.Early.Band := ⟨150,32,7225,2215,0⟩
private theorem p94_886_paidEntry118_ok : Gain.Early.Paid p94_886_paidEntry118 := by decide +kernel

private theorem p94_886_cross75_27zone76 : FirstGrid.Region FirstGrid.band30 high579 27 31825 35000 107 := by decide +kernel
private theorem p94_886_cross75_27zone108 : FirstGrid.Region p94_886_paidEntry114 high579 27 31825 35000 129 := by decide +kernel
private theorem p94_886_cross75_27zone130 : FirstGrid.Region p94_886_paidEntry117 high589 27 31825 35000 139 := by decide +kernel
private theorem p94_886_cross75_27zone140 : FirstGrid.Region p94_886_paidEntry108 high639 27 31825 35000 153 := by decide +kernel
private theorem p94_886_cross75_27zone154 : FirstGrid.Region p94_886_paidEntry118 high709 27 31825 35000 171 := by decide +kernel
private theorem p94_886_cross75_27zone172 : FirstGrid.Region FirstGrid.band160 high780 27 31825 35000 175 := by decide +kernel

theorem cross75_27 (hp : p.σ=5) (hk : 27 ≤ k) (hu : k < 29)
    (hr : 31825 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1140 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 175)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h107 : i-j ≤ 107
  · have hg : 1140 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp FirstGrid.paid30 high579_ok p94_886_cross75_27zone76 hg (by omega) hi hr hR
      (show 76 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 30 by omega) hn
  by_cases h129 : i-j ≤ 129
  · have hg : 1140 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp p94_886_paidEntry114_ok high579_ok p94_886_cross75_27zone108 hg (by omega) hi hr hR
      (show 100 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 32 by omega) hn
  by_cases h139 : i-j ≤ 139
  · have hg : 1160 ≤ spanGap i j := corner (d:=130) (t:=137) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp p94_886_paidEntry117_ok high589_ok p94_886_cross75_27zone130 hg (by omega) hi hr hR
      (show 130 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 32 by omega) hn
  by_cases h153 : i-j ≤ 153
  · have hg : 1260 ≤ spanGap i j := corner (d:=140) (t:=146) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp p94_886_paidEntry108_ok high639_ok p94_886_cross75_27zone140 hg (by omega) hi hr hR
      (show 140 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 35 by omega) hn
  by_cases h171 : i-j ≤ 171
  · have hg : 1400 ≤ spanGap i j := corner (d:=154) (t:=160) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp p94_886_paidEntry118_ok high709_ok p94_886_cross75_27zone154 hg (by omega) hi hr hR
      (show 150 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 32 by omega) hn
  have hg : 1560 ≤ spanGap i j := corner (d:=172) (t:=177) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact FirstGrid.reject hp FirstGrid.paid160 high780_ok p94_886_cross75_27zone172 hg (by omega) hi hr hR
    (show 160 ≤ i-j by omega) (by omega) hk (show k ≤ 30 by omega)
    (show k < 35 by omega) hn

private theorem p94_886_cross75_29zone76 : FirstGrid.Region FirstGrid.band30 high556 29 31825 35000 104 := by decide +kernel
private theorem p94_886_cross75_29zone105 : FirstGrid.Region p94_886_paidEntry114 high556 29 31825 35000 120 := by decide +kernel
private theorem p94_886_cross75_29zone121 : FirstGrid.Region p94_886_paidEntry116 high556 29 31825 35000 123 := by decide +kernel
private theorem p94_886_cross75_29zone124 : FirstGrid.Region p94_886_paidEntry116 high579 29 31825 35000 146 := by decide +kernel
private theorem p94_886_cross75_29zone147 : FirstGrid.Region p94_886_paidEntry108 high639 29 31825 35000 169 := by decide +kernel
private theorem p94_886_cross75_29zone170 : FirstGrid.Region FirstGrid.band160 high780 29 31825 35000 173 := by decide +kernel

theorem cross75_29 (hp : p.σ=5) (hk : 29 ≤ k) (hu : k < 30)
    (hr : 31825 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1120 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 173)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h104 : i-j ≤ 104
  · have hg : 1100 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp FirstGrid.paid30 high556_ok p94_886_cross75_29zone76 hg (by omega) hi hr hR
      (show 76 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 30 by omega) hn
  by_cases h120 : i-j ≤ 120
  · have hg : 1100 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp p94_886_paidEntry114_ok high556_ok p94_886_cross75_29zone105 hg (by omega) hi hr hR
      (show 100 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 32 by omega) hn
  by_cases h123 : i-j ≤ 123
  · have hg : 1100 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp p94_886_paidEntry116_ok high556_ok p94_886_cross75_29zone121 hg (by omega) hi hr hR
      (show 120 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 32 by omega) hn
  by_cases h146 : i-j ≤ 146
  · have hg : 1140 ≤ spanGap i j := corner (d:=124) (t:=134) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp p94_886_paidEntry116_ok high579_ok p94_886_cross75_29zone124 hg (by omega) hi hr hR
      (show 120 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 32 by omega) hn
  by_cases h169 : i-j ≤ 169
  · have hg : 1260 ≤ spanGap i j := corner (d:=147) (t:=156) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp p94_886_paidEntry108_ok high639_ok p94_886_cross75_29zone147 hg (by omega) hi hr hR
      (show 140 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 35 by omega) hn
  have hg : 1560 ≤ spanGap i j := corner (d:=170) (t:=178) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact FirstGrid.reject hp FirstGrid.paid160 high780_ok p94_886_cross75_29zone170 hg (by omega) hi hr hR
    (show 160 ≤ i-j by omega) (by omega) hk (show k ≤ 30 by omega)
    (show k < 35 by omega) hn

private theorem p94_886_cross75_30zone76 : FirstGrid.Region FirstGrid.band32 high556 30 31825 35000 93 := by decide +kernel
private theorem p94_886_cross75_30zone94 : FirstGrid.Region p94_886_paidEntry113 high556 30 31825 35000 121 := by decide +kernel
private theorem p94_886_cross75_30zone122 : FirstGrid.Region p94_886_paidEntry116 high573 30 31825 35000 135 := by decide +kernel
private theorem p94_886_cross75_30zone136 : FirstGrid.Region p94_886_paidEntry117 high596 30 31825 35000 145 := by decide +kernel
private theorem p94_886_cross75_30zone146 : FirstGrid.Region p94_886_paidEntry108 high646 30 31825 35000 161 := by decide +kernel
private theorem p94_886_cross75_30zone162 : FirstGrid.Region FirstGrid.band160 high736 30 31825 35000 172 := by decide +kernel

theorem cross75_30 (hp : p.σ=5) (hk : 30 ≤ k) (hu : k < 32)
    (hr : 31825 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1120 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 172)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h93 : i-j ≤ 93
  · have hg : 1100 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp FirstGrid.paid32 high556_ok p94_886_cross75_30zone76 hg (by omega) hi hr hR
      (show 76 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 32 by omega) hn
  by_cases h121 : i-j ≤ 121
  · have hg : 1100 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp p94_886_paidEntry113_ok high556_ok p94_886_cross75_30zone94 hg (by omega) hi hr hR
      (show 91 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 32 by omega) hn
  by_cases h135 : i-j ≤ 135
  · have hg : 1140 ≤ spanGap i j := corner (d:=122) (t:=134) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp p94_886_paidEntry116_ok high573_ok p94_886_cross75_30zone122 hg (by omega) hi hr hR
      (show 120 ≤ i-j by omega) (by omega) hk (show k ≤ 38 by omega)
      (show k < 32 by omega) hn
  by_cases h145 : i-j ≤ 145
  · have hg : 1180 ≤ spanGap i j := corner (d:=136) (t:=147) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp p94_886_paidEntry117_ok high596_ok p94_886_cross75_30zone136 hg (by omega) hi hr hR
      (show 130 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 32 by omega) hn
  by_cases h161 : i-j ≤ 161
  · have hg : 1280 ≤ spanGap i j := corner (d:=146) (t:=156) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp p94_886_paidEntry108_ok high646_ok p94_886_cross75_30zone146 hg (by omega) hi hr hR
      (show 140 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 35 by omega) hn
  have hg : 1460 ≤ spanGap i j := corner (d:=162) (t:=171) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact FirstGrid.reject hp FirstGrid.paid160 high736_ok p94_886_cross75_30zone162 hg (by omega) hi hr hR
    (show 160 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
    (show k < 35 by omega) hn

private def p94_886_cross75_32cut556 : Gain.Quote := {high556 with k := 34}
private theorem p94_886_cross75_32cut556_ok : Gain.Good p94_886_cross75_32cut556 := limit_quote high556_ok (k:=34) (by decide)
private theorem p94_886_cross75_32zone76 : Gain.Rapid.Band p94_886_cross75_32cut556 32 31825 35000 1900 2000 1616 := by decide +kernel
private theorem p94_886_cross75_32zone81 : Gain.Rapid.Band p94_886_cross75_32cut556 32 31825 35000 2025 2075 1560 := by decide +kernel
private theorem p94_886_cross75_32zone84 : FirstGrid.Region p94_886_paidEntry84 high556 32 31825 35000 106 := by decide +kernel
private theorem p94_886_cross75_32zone107 : FirstGrid.Region p94_886_paidEntry103 high556 32 31825 35000 136 := by decide +kernel
private theorem p94_886_cross75_32zone137 : FirstGrid.Region p94_886_paidEntry107 high646 32 31825 35000 169 := by decide +kernel

theorem cross75_32 (hp : p.σ=5) (hk : 32 ≤ k) (hu : k < 35)
    (hr : 31825 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1100 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 169)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h80 : i-j ≤ 80
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_886_cross75_32cut556_ok p94_886_cross75_32zone76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 34 by omega) (by simp) hn
  by_cases h83 : i-j ≤ 83
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_886_cross75_32cut556_ok p94_886_cross75_32zone81 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 34 by omega) (by simp) hn
  by_cases h106 : i-j ≤ 106
  · have hg : 1100 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp p94_886_paidEntry84_ok high556_ok p94_886_cross75_32zone84 hg (by omega) hi hr hR
      (show 84 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 35 by omega) hn
  by_cases h136 : i-j ≤ 136
  · have hg : 1100 ≤ spanGap i j := by omega
    exact FirstGrid.reject hp p94_886_paidEntry103_ok high556_ok p94_886_cross75_32zone107 hg (by omega) hi hr hR
      (show 105 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 35 by omega) hn
  have hg : 1280 ≤ spanGap i j := corner (d:=137) (t:=150) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact FirstGrid.reject hp p94_886_paidEntry107_ok high646_ok p94_886_cross75_32zone137 hg (by omega) hi hr hR
    (show 130 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
    (show k < 35 by omega) hn

private def p94_886_cross75_35acut556 : Gain.Quote := {high556 with k := 35}
private theorem p94_886_cross75_35acut556_ok : Gain.Good p94_886_cross75_35acut556 := limit_quote high556_ok (k:=35) (by decide)
private theorem p94_886_cross75_35azone76 : Gain.Rapid.Band p94_886_cross75_35acut556 35 31825 33400 1900 2425 1652 := by decide +kernel
private theorem p94_886_cross75_35azone98 : Gain.Rapid.Band p94_886_cross75_35acut556 35 31825 33400 2450 2725 1424 := by decide +kernel
private theorem p94_886_cross75_35azone110 : Gain.Rapid.Band p94_886_cross75_35acut556 35 31825 33400 2750 2850 1320 := by decide +kernel
private theorem p94_886_cross75_35azone115 : Gain.Rapid.Band p94_886_cross75_35acut556 35 31825 33400 2875 2900 1281 := by decide +kernel
private theorem p94_886_cross75_35azone117 : Gain.Rapid.Band p94_886_cross75_35acut556 35 31825 33400 2925 2925 1265 := by decide +kernel
private def p94_886_cross75_35acut573 : Gain.Quote := {high573 with k := 35}
private theorem p94_886_cross75_35acut573_ok : Gain.Good p94_886_cross75_35acut573 := limit_quote high573_ok (k:=35) (by decide)
private theorem p94_886_cross75_35azone118 : Gain.Rapid.Band p94_886_cross75_35acut573 35 31825 33400 2950 3000 1258 := by decide +kernel
private theorem p94_886_cross75_35azone121 : Gain.Rapid.Band p94_886_cross75_35acut573 35 31825 33400 3025 3025 1236 := by decide +kernel
private theorem p94_886_cross75_35azone122 : Gain.Rapid.Band p94_886_cross75_35acut573 35 31825 33400 3050 3050 1229 := by decide +kernel
private def p94_886_cross75_35acut596 : Gain.Quote := {high596 with k := 35}
private theorem p94_886_cross75_35acut596_ok : Gain.Good p94_886_cross75_35acut596 := limit_quote high596_ok (k:=35) (by decide)
private theorem p94_886_cross75_35azone123 : Gain.Rapid.Band p94_886_cross75_35acut596 35 31825 33400 3075 3250 1222 := by decide +kernel
private theorem p94_886_cross75_35azone131 : Gain.Rapid.Band p94_886_cross75_35acut596 35 31825 33400 3275 3350 1167 := by decide +kernel
private def p94_886_cross75_35acut646 : Gain.Quote := {high646 with k := 35}
private theorem p94_886_cross75_35acut646_ok : Gain.Good p94_886_cross75_35acut646 := limit_quote high646_ok (k:=35) (by decide)
private theorem p94_886_cross75_35azone135 : Gain.Rapid.Band p94_886_cross75_35acut646 35 31825 33400 3375 3700 1141 := by decide +kernel
private theorem p94_886_cross75_35azone149 : Gain.Rapid.Band p94_886_cross75_35acut646 35 31825 33400 3725 3850 1058 := by decide +kernel
private theorem p94_886_cross75_35azone155 : Gain.Rapid.Band p94_886_cross75_35acut646 35 31825 33400 3875 3900 1026 := by decide +kernel
private def p94_886_cross75_35acut736 : Gain.Quote := {high736 with k := 35}
private theorem p94_886_cross75_35acut736_ok : Gain.Good p94_886_cross75_35acut736 := limit_quote high736_ok (k:=35) (by decide)
private theorem p94_886_cross75_35azone157 : Gain.Rapid.Band p94_886_cross75_35acut736 35 31825 33400 3925 4150 1016 := by decide +kernel

theorem cross75_35a (hp : p.σ=5) (hk : 35 ≤ k) (hu : k < 36)
    (hr : 31825 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 33400)
    (hi : i ≤ 416) (_hm : 1100 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 166)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h97 : i-j ≤ 97
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_886_cross75_35acut556_ok p94_886_cross75_35azone76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h109 : i-j ≤ 109
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_886_cross75_35acut556_ok p94_886_cross75_35azone98 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h114 : i-j ≤ 114
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_886_cross75_35acut556_ok p94_886_cross75_35azone110 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h116 : i-j ≤ 116
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_886_cross75_35acut556_ok p94_886_cross75_35azone115 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h117 : i-j ≤ 117
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_886_cross75_35acut556_ok p94_886_cross75_35azone117 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h120 : i-j ≤ 120
  · have hg : 1140 ≤ spanGap i j := corner (d:=118) (t:=138) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_886_cross75_35acut573_ok p94_886_cross75_35azone118 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h121 : i-j ≤ 121
  · have hg : 1140 ≤ spanGap i j := corner (d:=121) (t:=140) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_886_cross75_35acut573_ok p94_886_cross75_35azone121 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h122 : i-j ≤ 122
  · have hg : 1140 ≤ spanGap i j := corner (d:=122) (t:=141) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_886_cross75_35acut573_ok p94_886_cross75_35azone122 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h130 : i-j ≤ 130
  · have hg : 1180 ≤ spanGap i j := corner (d:=123) (t:=142) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_886_cross75_35acut596_ok p94_886_cross75_35azone123 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h134 : i-j ≤ 134
  · have hg : 1180 ≤ spanGap i j := corner (d:=131) (t:=149) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_886_cross75_35acut596_ok p94_886_cross75_35azone131 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h148 : i-j ≤ 148
  · have hg : 1280 ≤ spanGap i j := corner (d:=135) (t:=153) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_886_cross75_35acut646_ok p94_886_cross75_35azone135 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h154 : i-j ≤ 154
  · have hg : 1280 ≤ spanGap i j := corner (d:=149) (t:=165) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_886_cross75_35acut646_ok p94_886_cross75_35azone149 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h156 : i-j ≤ 156
  · have hg : 1280 ≤ spanGap i j := corner (d:=155) (t:=170) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_886_cross75_35acut646_ok p94_886_cross75_35azone155 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  have hg : 1460 ≤ spanGap i j := corner (d:=157) (t:=172) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp p94_886_cross75_35acut736_ok p94_886_cross75_35azone157 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 35 by omega) (by simp) hn

private def p94_886_cross75_35bcut556 : Gain.Quote := {high556 with k := 35}
private theorem p94_886_cross75_35bcut556_ok : Gain.Good p94_886_cross75_35bcut556 := limit_quote high556_ok (k:=35) (by decide)
private theorem p94_886_cross75_35bzone76 : Gain.Rapid.Band p94_886_cross75_35bcut556 35 33400 35000 1900 2500 1652 := by decide +kernel
private theorem p94_886_cross75_35bzone101 : Gain.Rapid.Band p94_886_cross75_35bcut556 35 33400 35000 2525 2800 1397 := by decide +kernel
private theorem p94_886_cross75_35bzone113 : Gain.Rapid.Band p94_886_cross75_35bcut556 35 33400 35000 2825 2925 1296 := by decide +kernel
private def p94_886_cross75_35bcut573 : Gain.Quote := {high573 with k := 35}
private theorem p94_886_cross75_35bcut573_ok : Gain.Good p94_886_cross75_35bcut573 := limit_quote high573_ok (k:=35) (by decide)
private theorem p94_886_cross75_35bzone118 : Gain.Rapid.Band p94_886_cross75_35bcut573 35 33400 35000 2950 3050 1258 := by decide +kernel
private def p94_886_cross75_35bcut596 : Gain.Quote := {high596 with k := 35}
private theorem p94_886_cross75_35bcut596_ok : Gain.Good p94_886_cross75_35bcut596 := limit_quote high596_ok (k:=35) (by decide)
private theorem p94_886_cross75_35bzone123 : Gain.Rapid.Band p94_886_cross75_35bcut596 35 33400 35000 3075 3325 1222 := by decide +kernel
private theorem p94_886_cross75_35bzone134 : Gain.Rapid.Band p94_886_cross75_35bcut596 35 33400 35000 3350 3425 1147 := by decide +kernel
private def p94_886_cross75_35bcut646 : Gain.Quote := {high646 with k := 35}
private theorem p94_886_cross75_35bcut646_ok : Gain.Good p94_886_cross75_35bcut646 := limit_quote high646_ok (k:=35) (by decide)
private theorem p94_886_cross75_35bzone138 : Gain.Rapid.Band p94_886_cross75_35bcut646 35 33400 35000 3450 3775 1122 := by decide +kernel
private theorem p94_886_cross75_35bzone152 : Gain.Rapid.Band p94_886_cross75_35bcut646 35 33400 35000 3800 3925 1042 := by decide +kernel
private def p94_886_cross75_35bcut736 : Gain.Quote := {high736 with k := 35}
private theorem p94_886_cross75_35bcut736_ok : Gain.Good p94_886_cross75_35bcut736 := limit_quote high736_ok (k:=35) (by decide)
private theorem p94_886_cross75_35bzone158 : Gain.Rapid.Band p94_886_cross75_35bcut736 35 33400 35000 3950 4150 1011 := by decide +kernel

theorem cross75_35b (hp : p.σ=5) (hk : 35 ≤ k) (hu : k < 36)
    (hr : 33400 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 35000)
    (hi : i ≤ 416) (_hm : 1100 ≤ spanGap i j) (hd : 76 ≤ i-j) (hd' : i-j ≤ 166)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h100 : i-j ≤ 100
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_886_cross75_35bcut556_ok p94_886_cross75_35bzone76 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h112 : i-j ≤ 112
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_886_cross75_35bcut556_ok p94_886_cross75_35bzone101 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h117 : i-j ≤ 117
  · have hg : 1100 ≤ spanGap i j := by omega
    exact Gain.Rapid.exclude hp p94_886_cross75_35bcut556_ok p94_886_cross75_35bzone113 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h122 : i-j ≤ 122
  · have hg : 1140 ≤ spanGap i j := corner (d:=118) (t:=138) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_886_cross75_35bcut573_ok p94_886_cross75_35bzone118 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h133 : i-j ≤ 133
  · have hg : 1180 ≤ spanGap i j := corner (d:=123) (t:=142) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_886_cross75_35bcut596_ok p94_886_cross75_35bzone123 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h137 : i-j ≤ 137
  · have hg : 1180 ≤ spanGap i j := corner (d:=134) (t:=152) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_886_cross75_35bcut596_ok p94_886_cross75_35bzone134 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h151 : i-j ≤ 151
  · have hg : 1280 ≤ spanGap i j := corner (d:=138) (t:=155) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_886_cross75_35bcut646_ok p94_886_cross75_35bzone138 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  by_cases h157 : i-j ≤ 157
  · have hg : 1280 ≤ spanGap i j := corner (d:=152) (t:=168) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp p94_886_cross75_35bcut646_ok p94_886_cross75_35bzone152 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 35 by omega) (by simp) hn
  have hg : 1460 ≤ spanGap i j := corner (d:=158) (t:=173) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp p94_886_cross75_35bcut736_ok p94_886_cross75_35bzone158 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 35 by omega) (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end
