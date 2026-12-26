/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWCP64Boxes_M
public import WitsBenchmark.V14CP64Sweep

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 180000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b l h z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

variable {B w t D : ℕ}

theorem free_pressure (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : centerLo A ≤ a) (hl₀ : m ≤ a-r) (hb : WeightBand a m β)
    (hq : node J ≤ q) (hc : Candidate T (R (p.fit T)) a q u)
    (hl : K+3132 ≤ l) (hK : 468 ≤ K)
    (hd : u-a ∈ Icc ((l:ℝ)/1000) ((h:ℝ)/1000))
    (hM : Numeric.trial z ≤ floorProb p A J m) (hz : 0 < z)
    (hW : Numeric.trial w ≤ floorProb p A J 0) (hw : Numeric.trial w ≤ Numeric.trial z)
    (hβ : (Numeric.trial z-Numeric.trial w)*β ≤ Numeric.trial z*((B:ℝ)/1000))
    (hj : leftSignal T (a+q)-a ≤ (K:ℝ)/1000) :
    (u-leftSignal T (a+q))^2 * val (tally z (h+B) (l-K+468)) ≤ R (p.fit T) u := by
  have hk' : p.k^2=0.04 := by rw [hk];norm_num
  have h₀ : (K:ℝ)+3132 ≤ l := by exact_mod_cast hl
  have hn : 3600 ≤ l-K+468 := by omega
  have hg : 0 < (((l-K+468:ℕ):ℝ)-468)/1000 := by
    have h₁ : (3600:ℝ) ≤ ((l-K+468:ℕ):ℝ) := by exact_mod_cast hn
    linarith only [h₁]
  have he : (((l-K+468:ℕ):ℝ)-468)/1000 ≤ u-leftSignal T (a+q) := by
    rw [Nat.cast_add,Nat.cast_sub (by omega)]
    push_cast
    linarith only [hd.1,hj]
  have ho' : Opt (p.k^2) (R (p.fit T)) (a+q) u := by rw [hk'];exact hc.chosen
  have h₁ := subset_edge hl hK
  have hbar := barrier_cost (B:=baseOdds (Numeric.trial z) ((h:ℝ)/1000+(B:ℝ)/1000))
    ht ho' (hg.trans_le he) le_rfl measurableSet_Ioc (fun _ hy => (h₁ hy).2)
    (fun _ => mul_pos (Numeric.positive hz) (Real.exp_pos _))
    (fun _ hy => split_odds ht hp hk' hi ho hl₀ hb ha hq
      (by unfold node; positivity) hM hW (by positivity) (by unfold Numeric.trial;positivity)
      hw hβ hd.2 (by linarith only [hd.1,(h₁ hy).1]))
  rw [show (h:ℝ)/1000+(B:ℝ)/1000=((h+B:ℕ):ℝ)/1000 by push_cast;ring] at hbar
  have hh := risk_sum (D:=((h+B:ℕ):ℝ)/1000) (Numeric.positive hz) (by positivity)
    hg he (count (l-K+468))
  exact (mul_le_mul_of_nonneg_left (price61 hn hz) (sq_nonneg _)).trans (hh.trans hbar)


theorem free_payment (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : centerLo A ≤ a) (hl₀ : m ≤ a-r) (hb : WeightBand a m β)
    (hq : node J ≤ q) (hc : Candidate T (R (p.fit T)) a q u)
    (hl : 4.025 ≤ u-a) (hv : 0.27 ≤ R (p.fit T) u)
    (hm : (width b:ℝ)/40 ≤ m) (hw : β=(b:ℝ)/40)
    (hK : 468 ≤ K) (hj : leftSignal T (a+q)-a ≤ (K:ℝ)/1000)
    (hQ : q ≤ (Q:ℝ)/1000) (hC : R (p.fit T) a < (C:ℝ)/1000)
    {steps : List (ℕ × ℕ)} (he : Grid A J b z w B Q K C D steps) : False := by
  obtain ⟨h₀,hz,hW,hb',hz',hw',hD,hv',hG⟩ := he
  obtain ⟨hw₁,hw₂⟩ := mix_beta hW hb' hw
  have hM := Numeric.mass (p:=p) (s:=A) (j:=J) hp h₀ hm hz'
  have hN := Numeric.mass (p:=p) (s:=A) (j:=J) (w:=0) (m:=0) hp
    (by unfold origin;omega) (by norm_num) hw'
  have h₁ := size_limit hc hv (by linarith only [ho.lower]) hQ hC hD hv'
  obtain ⟨l,h,t,hx,hd⟩ := cover hG
    (by norm_num;linarith only [hl] : ((4025:ℕ):ℝ)/1000 ≤ u-a) h₁
  have hP := free_pressure ht hp hk hi ho ha hl₀ hb hq hc hx.1 hK hd hM hz hN hw₁ hw₂ hj
  have hg := paid (r:=u-(a+q)) hx hP hj (by linarith only [hd.1])
    (by linarith only [hd.1]) (by linarith only [ho.lower]) hQ hv
  linarith only [hg,trace_square ho hc.chosen,hC]
theorem tile19_109 : Grid 19 109 5 20451 5702 91 2800 504 220 5368 [(4469, 504), (4756, 504), (4939, 504), (5060, 504), (5143, 504), (5202, 504), (5246, 504), (5279, 504), (5304, 504), (5332, 428), (5368, 320)] := BW.Fee.grid_of (by decide +kernel)
theorem tile19_112 : Grid 19 112 5 21694 6090 90 2825 509 220 5420 [(4476, 509), (4764, 509), (4946, 509), (5064, 509), (5144, 509), (5200, 509), (5240, 509), (5269, 509), (5291, 509), (5307, 509), (5319, 509), (5328, 509), (5335, 509), (5342, 496), (5350, 475), (5358, 450), (5368, 424), (5380, 388), (5396, 340), (5420, 263)] := BW.Fee.grid_of (by decide +kernel)
theorem tile24_113 : Grid 24 113 5 27833 7250 93 2875 518 220 5524 [(4532, 518), (4847, 518), (5040, 518), (5163, 518), (5245, 518), (5301, 518), (5341, 518), (5370, 518), (5391, 518), (5406, 518), (5418, 518), (5427, 518), (5434, 518), (5439, 517), (5444, 502), (5449, 487), (5455, 472), (5461, 453), (5468, 433), (5476, 408), (5486, 378), (5499, 337), (5518, 273), (5524, 132)] := BW.Fee.grid_of (by decide +kernel)
theorem tile30_115 : Grid 30 115 5 38302 9110 96 2925 527 220 5628 [(4610, 527), (4962, 527), (5172, 527), (5304, 527), (5391, 527), (5451, 527), (5494, 527), (5525, 527), (5548, 527), (5569, 493), (5591, 424), (5618, 337), (5628, 175)] := BW.Fee.grid_of (by decide +kernel)
theorem tile34_117 : Grid 34 117 5 48259 10797 98 2950 531 220 5680 [(4671, 531), (5053, 531), (5278, 531), (5419, 531), (5514, 531), (5581, 531), (5630, 531), (5680, 393)] := BW.Fee.grid_of (by decide +kernel)

theorem late_limits (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (he : a < 20) (ha : 14.75 ≤ a)
    (hq : 2.725 ≤ q) (hc : Candidate T (R (p.fit T)) a q u)
    (hd : 4.025 ≤ u-a) (hv : 0.27 ≤ R (p.fit T) u) :
    2.825 < q ∧ (16 ≤ a → 2.875 < q) ∧ (17.5 ≤ a → 2.925 < q) ∧
    (18.5 ≤ a → 2.95 < q) := by
  have hb : WeightBand a 1.9 0.125 := Or.inl ⟨he,Or.inl ⟨rfl,rfl⟩⟩
  have hm : (width 5:ℝ)/40 ≤ 1.9 := by norm_num [width]
  have hc' : R (p.fit T) a < ((220:ℕ):ℝ)/1000 := by linarith only [hi.risk]
  have H {i j z w B Q K D : ℕ} {l : List (ℕ × ℕ)}
      (h : Grid i j 5 z w B Q K 220 D l) (ha' : centerLo i ≤ a)
      (hj : node j ≤ q) (hu : q ≤ (Q:ℝ)/1000) (h₁ : 468 ≤ K)
      (h₂ : 0.18*q ≤ (K:ℝ)/1000) (h₃ : q ≤ 3) : False := by
    have hg := hc.gap
    rw [Saving.Near.rate,if_pos h₃] at hg
    exact free_payment ht hp hk hi ho ha' (min_incoming hi) hb hj hc hd hv hm
      (by norm_num) h₁ (by linarith only [hg,h₂]) hu hc' h
  have h112 : 2.8 < q := by
    by_contra! hq'
    apply H tile19_109
    · norm_num [centerLo];linarith only [ha]
    · norm_num [node];linarith only [hq]
    · norm_num;linarith only [hq']
    · decide
    · norm_num;linarith only [hq']
    linarith only [hq']
  have h113 : 2.825 < q := by
    by_contra! hq'
    apply H tile19_112
    · norm_num [centerLo];linarith only [ha]
    · norm_num [node];linarith only [h112]
    · norm_num;linarith only [hq']
    · decide
    · norm_num;linarith only [hq']
    linarith only [hq']
  have h115 (hh : 16 ≤ a) : 2.875 < q := by
    by_contra! hq'
    apply H tile24_113
    · norm_num [centerLo];linarith only [hh]
    · norm_num [node];linarith only [h113]
    · norm_num;linarith only [hq']
    · decide
    · norm_num;linarith only [hq']
    linarith only [hq']
  have h117 (hh : 17.5 ≤ a) : 2.925 < q := by
    by_contra! hq'
    apply H tile30_115
    · norm_num [centerLo];linarith only [hh]
    · norm_num [node];linarith only [h115 (by linarith only [hh])]
    · norm_num;linarith only [hq']
    · decide
    · norm_num;linarith only [hq']
    linarith only [hq']
  have h118 (hh : 18.5 ≤ a) : 2.95 < q := by
    by_contra! hq'
    apply H tile34_117
    · norm_num [centerLo];linarith only [hh]
    · norm_num [node];linarith only [h117 (by linarith only [hh])]
    · norm_num;linarith only [hq']
    · decide
    · norm_num;linarith only [hq']
    linarith only [hq']
  exact ⟨h113,h115,h117,h118⟩
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted
