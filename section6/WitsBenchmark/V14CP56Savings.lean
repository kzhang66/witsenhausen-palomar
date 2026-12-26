/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP56Lower
public import WitsBenchmark.V14NewRapidRows40Advanced

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows60Rapid.FirstGrid
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc (pt)
set_option maxHeartbeats 32000000
set_option maxRecDepth 64000
set_option Elab.async false
variable {p : Parameters} {s i j k r t n : ℕ} {b : Early.Band}
variable {m L β ξ c y w : ℝ}

def rebate (r : ℕ) (b : Early.Band) :=
  0.0008*pt (leftRate r)+Early.quad b*pt (firstCost r)+(Early.slack b+0.000025)+
        0.10*pt (lastCost r)

theorem full_price (hp : p.σ=5) (hn : Necessary p false s i j k m L β ξ c y w)
    (hb : Early.Rows40Advanced.Raised b) (hq : 2000 ≤ b.Q) (hd : b.L ≤ i-j)
    (hd' : j+2 ≤ i) (hk : k < b.K) (hr : 0 < r) (hR : r ≤ radius s j) :
    (k:ℝ)/100 +
      trunk p (pt (radius s j)) (pt (radius s j+275)) (pt (width i j)) (pt (width i j+25))
      - rebate r b ≤ y := by
  have hd₁ : 0 ≤ floorD i j := by
    unfold floorD node
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by norm_num))
  have hd₂ : floorD i j+0.025 ≤ 32 := by
    have hx : (i:ℝ) ≤ 489 := by exact_mod_cast hn.indices.2.2.1
    unfold floorD node
    linarith only [hx,Nat.cast_nonneg (α:=ℝ) j]
  have he : floorD i j = ((i-j:ℕ):ℝ)/40 := by
    unfold floorD node
    rw [Nat.cast_sub (by omega)]
    ring
  have he' : ((i-j:ℕ):ℝ)/40 = pt (width i j) := by
    unfold pt width
    push_cast
    ring
  have hf : floorV k+0.01 = ((k:ℝ)+1)/100 := by unfold floorV;ring
  have h₁ : centerLo s+node j=pt (radius s j) := by
    unfold centerLo node pt radius
    push_cast
    ring
  have h₂ : centerHi s+(node j+0.025)=pt (radius s j+275) := by
    unfold centerHi centerLo node pt radius
    push_cast
    ring
  have hs := hn.saving hd₁ hd₂ (by simp)
  rw [he,hf,h₁,h₂] at hs
  have h₃ := (hs _ (Early.Rows40Advanced.raised_valid hb hd hk false _)).1
  have h₄ := Rows40Advanced.raised_uniform hp hr hR hb hq hd (by omega) hk
  have h₅ := (sub_le_sub le_rfl h₄).trans h₃
  have h₆ : pt (width i j+25) = pt (width i j)+0.025 := by
    rw [Calc.sum_val]
    norm_num [pt]
  rw [h₆,← he']
  exact h₅

theorem rebate_bound (hp : p.σ=5) (hn : Necessary p false s i j k m L β ξ c y w)
    (hb : Early.Rows40Advanced.Raised b) (hq : 2000 ≤ b.Q) (hd : b.L ≤ i-j)
    (hd' : j+2 ≤ i) (hk : k < b.K) (hr : 0 < r) (hR : r ≤ radius s j)
    (hc : Calc.Rebate.Cert (radius s j+275) (radius s j+275+(width i j+25)) t n) :
    let a := radius s j
    let d := width i j
    (k:ℝ)/100 + 0.04*(pt n + (25+(pt a+pt d)^2 - (Calc.hiH a).val*(pt a+2*pt d)
      - (Calc.charge a (a+d)).val)) - rebate r b ≤ y := by
  have hy := full_price hp hn hb hq hd hd' hk hr hR
  have hw := Calc.Rebate.trunk_floor hp (hr.trans_le hR) (by omega) hc (le_refl (width i j))
  exact (sub_le_sub (add_le_add le_rfl hw) le_rfl).trans hy

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows60Rapid.FirstGrid
