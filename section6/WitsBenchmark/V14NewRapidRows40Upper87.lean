/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows40Bid1
public import WitsBenchmark.V14NewRapidRows40Gap
public import WitsBenchmark.V14CP51Cap
public import WitsBenchmark.V14NewRapidRows60UpperQuotes
public import WitsBenchmark.V14NewRapidRows60Gain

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
open Gain.Rows60Rapid Gain.Rows60Pack Gain.Rows40Pack

theorem cornerJ {K d t : ℕ} (hk : K ≤ k) (hd : d ≤ i-j)
    (hj : 131 ≤ j) (hc : t ≤ 131 ∨ 8800+t*t ≤ 400*K+d*d) (hji : j ≤ i)
    (hn : Necessary p false s i j k m L β ξ c y w) : t ≤ j := by
  rcases hc with he|he
  · exact he.trans hj
  have hx := (Rows60.exact_price hn.gate hji).1
  by_contra! ht
  have h₁ := Nat.mul_le_mul hd hd
  have h₂ := Nat.mul_le_mul (show j+1 ≤ t by omega) (show j+1 ≤ t by omega)
  omega
private def bid87_lower40_104 : Gain.Quote := {lower40_104 with k := 93}
private theorem bid87_lower40_104_ok : Gain.Good bid87_lower40_104 :=
  limit_quote lower40_104_ok (k:=93) (by decide)
private theorem band87_1 :
    Gain.Rows60Rapid.Band bid87_lower40_104 87 24025 29475 25 450 4823 := by decide +kernel
private theorem band87_19 :
    Gain.Rows60Rapid.Band bid87_lower40_104 87 24050 29475 475 875 4396 := by decide +kernel
private theorem band87_36 :
    Gain.Rows60Rapid.Band bid87_lower40_104 87 24125 29475 900 1250 4031 := by decide +kernel
private def bid87_452 : Gain.Quote := {high452 with k := 93}
private theorem bid87_452_ok : Gain.Good bid87_452 :=
  limit_quote high452_ok (k:=93) (by decide)
private theorem band87_51 :
    Gain.Rows60Rapid.Band bid87_452 87 24225 29475 1275 2050 3738 := by decide +kernel

theorem range87 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 131 ≤ j) (hJ : j ≤ 189) (hg : 800 ≤ spanGap i j)
    (hk : 87 ≤ k) (hK : k ≤ 93) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hU : i-j ≤ 82 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  have hR : Gain.Rows60Rapid.radius s j ≤ 29475 := by unfold Gain.Rows60Rapid.radius; omega
  by_cases h18 : i-j ≤ 18
  · have hj' := cornerJ (d:=1) (t:=161) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid87_lower40_104_ok band87_1 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h35 : i-j ≤ 35
  · have hj' := cornerJ (d:=19) (t:=162) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid87_lower40_104_ok band87_19 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  by_cases h50 : i-j ≤ 50
  · have hj' := cornerJ (d:=36) (t:=165) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid87_lower40_104_ok band87_36 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := cornerJ (d:=51) (t:=169) hk (by omega) hj (by decide) hd.le hn
  have hg' : 900 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid87_452_ok band87_51 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn
private def bid94_lower40_104 : Gain.Quote := {lower40_104 with k := 104}
private theorem bid94_lower40_104_ok : Gain.Good bid94_lower40_104 :=
  limit_quote lower40_104_ok (k:=104) (by decide)
private theorem band94_1 :
    Gain.Rows60Rapid.Band bid94_lower40_104 94 24225 29475 25 850 5099 := by decide +kernel
private theorem band94_35 :
    Gain.Rows60Rapid.Band bid94_lower40_104 94 24325 29475 875 1575 4323 := by decide +kernel

theorem range94 (hp : p.σ=5) (hs : 40 ≤ s) (hS : s < 60)
    (hj : 131 ≤ j) (hJ : j ≤ 189) (hg : 800 ≤ spanGap i j)
    (hk : 94 ≤ k) (hK : k ≤ 104) (hd : j < i)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have hU : i-j ≤ 63 := by
    by_contra! hx
    have := Nat.mul_le_mul hx hx
    omega
  have hi : i ≤ 416 := by omega
  have hR : Gain.Rows60Rapid.radius s j ≤ 29475 := by unfold Gain.Rows60Rapid.radius; omega
  by_cases h34 : i-j ≤ 34
  · have hj' := cornerJ (d:=1) (t:=169) hk (by omega) hj (by decide) hd.le hn
    have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
    exact Gain.Rows60Rapid.exclude hp bid94_lower40_104_ok band94_1 hg' hd.le hi
      (by unfold Gain.Rows60Rapid.radius; omega) hR
      (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
      hk hK (by simp) hn
  have hj' := cornerJ (d:=35) (t:=173) hk (by omega) hj (by decide) hd.le hn
  have hg' : 800 ≤ spanGap i j := by unfold spanGap at hg ⊢; omega
  exact Gain.Rows60Rapid.exclude hp bid94_lower40_104_ok band94_35 hg' hd.le hi
    (by unfold Gain.Rows60Rapid.radius; omega) hR
    (by unfold Gain.Rows60Rapid.width; omega) (by unfold Gain.Rows60Rapid.width; omega)
    hk hK (by simp) hn

theorem below87 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hS : s < 60) (hn : Necessary p false s i j k m L β ξ c y w) : k < 87 := by
  by_contra! hk
  obtain ⟨hj,hg⟩ := high_span hp hr hs hS (by omega) hn
  have hd := FineGate.Force.Curved.CutBills.universal_rows hp hS hr hn
  have hJ := (FineGate.Force.Curved.CutBills.row_edges hp hS hr hn).2.2.2
  have hc := cap hp hr hs hS hn
  by_cases h94 : 94 ≤ k
  · exact range94 hp hs hS hj hJ hg h94 (by omega) hd hc hn
  exact range87 hp hs hS hj hJ hg hk (by omega) hd hc hn

end Wits.Gaussian.V14.Geo.OuterTrial.Rows40
