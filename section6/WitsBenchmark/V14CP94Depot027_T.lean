/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP94Depot026_T
public import WitsBenchmark.V14CP94Depot019
public import WitsBenchmark.BP_V14CP94Depot007_M

@[expose] public section

/- V14NewRapidHigh780Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High780
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_535_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High780
end

/- V14NewRapidHighReceipts -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_536_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high589 : Quote := ⟨58,29,14,2259726149029420032,122682352964072269,605,382,54,188194613234529796096⟩
theorem high589_ok : Good high589 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_536_use_entries (q:=high589) (h:=570) (by decide +kernel) Acc.High589.trialOK_here Acc.High589.pricing⟩


def high639 : Quote := ⟨63,29,11,2605602600411473920,82525107464203962,587,382,51,188194613234529796096⟩
theorem high639_ok : Good high639 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_536_use_entries (q:=high639) (h:=555) (by decide +kernel) Acc.High639.trialOK_here Acc.High639.pricing⟩


def high709 : Quote := ⟨70,29,11,2490310449950789632,73115453125913011,559,394,46,254036156212971995136⟩
theorem high709_ok : Good high709 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_536_use_entries (q:=high709) (h:=530) (by decide +kernel) Acc.High709.trialOK_here Acc.High709.pricing⟩


def high780 : Quote := ⟨78,30,9,2720894750872158720,55822537581315835,541,393,43,247763981168100769792⟩
theorem high780_ok : Good high780 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_536_use_entries (q:=high780) (h:=515) (by decide +kernel) Acc.High780.trialOK_here Acc.High780.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewRapidHighTierRegions -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid.FirstGrid
set_option maxHeartbeats 45000000
set_option maxRecDepth 38000
set_option Elab.async false
theorem zone0 : Region band30 high589 27 36575 47000 114 := by decide +kernel
theorem zone1 : Region band115 high589 27 36575 47000 136 := by decide +kernel
theorem zone2 : Region band115 high639 27 36575 47000 152 := by decide +kernel
theorem zone3 : Region band115 high709 27 36575 47000 170 := by decide +kernel
theorem zone4 : Region band160 high709 27 37500 47000 171 := by decide +kernel
theorem zone5 : Region band160 high780 27 37500 47000 191 := by decide +kernel
theorem zone6 : Region band32 high573 30 36575 47000 90 := by decide +kernel
theorem zone7 : Region band34 high573 32 36575 47000 90 := by decide +kernel
theorem zone8 : Region band35 high573 34 36575 47000 90 := by decide +kernel
theorem zone9 : Region band91 high573 30 36575 47000 114 := by decide +kernel
theorem zone10 : Region band115 high573 30 36575 47000 125 := by decide +kernel
theorem zone11 : Region band115 high596 30 36575 47000 137 := by decide +kernel
theorem zone12 : Region band115 high646 30 36575 47000 158 := by decide +kernel
theorem zone13 : Region band115 high733 30 36575 47000 169 := by decide +kernel
theorem zone14 : Region band115 high733 31 36575 47000 187 := by decide +kernel
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

theorem test0 (hp : p.σ=5)
    (hr : 36575 ≤ radius s j) (hu : radius s j ≤ 47000)
    (hg : 1160 ≤ FineGate.Force.spanGap i j) (hi : i ≤ 416)
    (hd : 76 ≤ i-j) (he : i-j ≤ 114)
    (hk : 27 ≤ k) (hf : k < 30) :
    ¬ Necessary p false s i j k m L β ξ c y w :=
  reject hp paid30 high589_ok zone0 hg (by omega) hi hr hu hd he hk
    (show k ≤ 29 from by omega) (show k < 30 from by omega)

theorem test1 (hp : p.σ=5)
    (hr : 36575 ≤ radius s j) (hu : radius s j ≤ 47000)
    (hg : 1160 ≤ FineGate.Force.spanGap i j) (hi : i ≤ 416)
    (hd : 115 ≤ i-j) (he : i-j ≤ 136)
    (hk : 27 ≤ k) (hf : k < 30) :
    ¬ Necessary p false s i j k m L β ξ c y w :=
  reject hp paid115 high589_ok zone1 hg (by omega) hi hr hu hd he hk
    (show k ≤ 29 from by omega) (show k < 35 from by omega)

theorem test2 (hp : p.σ=5)
    (hr : 36575 ≤ radius s j) (hu : radius s j ≤ 47000)
    (hg : 1260 ≤ FineGate.Force.spanGap i j) (hi : i ≤ 416)
    (hd : 115 ≤ i-j) (he : i-j ≤ 152)
    (hk : 27 ≤ k) (hf : k < 30) :
    ¬ Necessary p false s i j k m L β ξ c y w :=
  reject hp paid115 high639_ok zone2 hg (by omega) hi hr hu hd he hk
    (show k ≤ 29 from by omega) (show k < 35 from by omega)

theorem test3 (hp : p.σ=5)
    (hr : 36575 ≤ radius s j) (hu : radius s j ≤ 47000)
    (hg : 1400 ≤ FineGate.Force.spanGap i j) (hi : i ≤ 416)
    (hd : 115 ≤ i-j) (he : i-j ≤ 170)
    (hk : 27 ≤ k) (hf : k < 30) :
    ¬ Necessary p false s i j k m L β ξ c y w :=
  reject hp paid115 high709_ok zone3 hg (by omega) hi hr hu hd he hk
    (show k ≤ 29 from by omega) (show k < 35 from by omega)

theorem test4 (hp : p.σ=5)
    (hr : 37500 ≤ radius s j) (hu : radius s j ≤ 47000)
    (hg : 1400 ≤ FineGate.Force.spanGap i j) (hi : i ≤ 416)
    (hd : 160 ≤ i-j) (he : i-j ≤ 171)
    (hk : 27 ≤ k) (hf : k < 30) :
    ¬ Necessary p false s i j k m L β ξ c y w :=
  reject hp paid160 high709_ok zone4 hg (by omega) hi hr hu hd he hk
    (show k ≤ 29 from by omega) (show k < 35 from by omega)

theorem test5 (hp : p.σ=5)
    (hr : 37500 ≤ radius s j) (hu : radius s j ≤ 47000)
    (hg : 1560 ≤ FineGate.Force.spanGap i j) (hi : i ≤ 416)
    (hd : 160 ≤ i-j) (he : i-j ≤ 191)
    (hk : 27 ≤ k) (hf : k < 31) :
    ¬ Necessary p false s i j k m L β ξ c y w :=
  reject hp paid160 high780_ok zone5 hg (by omega) hi hr hu hd he hk
    (show k ≤ 30 from by omega) (show k < 35 from by omega)

theorem test6 (hp : p.σ=5)
    (hr : 36575 ≤ radius s j) (hu : radius s j ≤ 47000)
    (hg : 1140 ≤ FineGate.Force.spanGap i j) (hi : i ≤ 416)
    (hd : 76 ≤ i-j) (he : i-j ≤ 90)
    (hk : 30 ≤ k) (hf : k < 32) :
    ¬ Necessary p false s i j k m L β ξ c y w :=
  reject hp paid32 high573_ok zone6 hg (by omega) hi hr hu hd he hk
    (show k ≤ 38 from by omega) (show k < 32 from by omega)

theorem test7 (hp : p.σ=5)
    (hr : 36575 ≤ radius s j) (hu : radius s j ≤ 47000)
    (hg : 1140 ≤ FineGate.Force.spanGap i j) (hi : i ≤ 416)
    (hd : 76 ≤ i-j) (he : i-j ≤ 90)
    (hk : 32 ≤ k) (hf : k < 34) :
    ¬ Necessary p false s i j k m L β ξ c y w :=
  reject hp paid34 high573_ok zone7 hg (by omega) hi hr hu hd he hk
    (show k ≤ 38 from by omega) (show k < 34 from by omega)

theorem test8 (hp : p.σ=5)
    (hr : 36575 ≤ radius s j) (hu : radius s j ≤ 47000)
    (hg : 1140 ≤ FineGate.Force.spanGap i j) (hi : i ≤ 416)
    (hd : 76 ≤ i-j) (he : i-j ≤ 90)
    (hk : 34 ≤ k) (hf : k < 35) :
    ¬ Necessary p false s i j k m L β ξ c y w :=
  reject hp paid35 high573_ok zone8 hg (by omega) hi hr hu hd he hk
    (show k ≤ 38 from by omega) (show k < 35 from by omega)

theorem test9 (hp : p.σ=5)
    (hr : 36575 ≤ radius s j) (hu : radius s j ≤ 47000)
    (hg : 1140 ≤ FineGate.Force.spanGap i j) (hi : i ≤ 416)
    (hd : 91 ≤ i-j) (he : i-j ≤ 114)
    (hk : 30 ≤ k) (hf : k < 35) :
    ¬ Necessary p false s i j k m L β ξ c y w :=
  reject hp paid91 high573_ok zone9 hg (by omega) hi hr hu hd he hk
    (show k ≤ 38 from by omega) (show k < 35 from by omega)

theorem test10 (hp : p.σ=5)
    (hr : 36575 ≤ radius s j) (hu : radius s j ≤ 47000)
    (hg : 1140 ≤ FineGate.Force.spanGap i j) (hi : i ≤ 416)
    (hd : 115 ≤ i-j) (he : i-j ≤ 125)
    (hk : 30 ≤ k) (hf : k < 35) :
    ¬ Necessary p false s i j k m L β ξ c y w :=
  reject hp paid115 high573_ok zone10 hg (by omega) hi hr hu hd he hk
    (show k ≤ 38 from by omega) (show k < 35 from by omega)

theorem test11 (hp : p.σ=5)
    (hr : 36575 ≤ radius s j) (hu : radius s j ≤ 47000)
    (hg : 1180 ≤ FineGate.Force.spanGap i j) (hi : i ≤ 416)
    (hd : 115 ≤ i-j) (he : i-j ≤ 137)
    (hk : 30 ≤ k) (hf : k < 35) :
    ¬ Necessary p false s i j k m L β ξ c y w :=
  reject hp paid115 high596_ok zone11 hg (by omega) hi hr hu hd he hk
    (show k ≤ 36 from by omega) (show k < 35 from by omega)

theorem test12 (hp : p.σ=5)
    (hr : 36575 ≤ radius s j) (hu : radius s j ≤ 47000)
    (hg : 1280 ≤ FineGate.Force.spanGap i j) (hi : i ≤ 416)
    (hd : 115 ≤ i-j) (he : i-j ≤ 158)
    (hk : 30 ≤ k) (hf : k < 35) :
    ¬ Necessary p false s i j k m L β ξ c y w :=
  reject hp paid115 high646_ok zone12 hg (by omega) hi hr hu hd he hk
    (show k ≤ 36 from by omega) (show k < 35 from by omega)

theorem test13 (hp : p.σ=5)
    (hr : 36575 ≤ radius s j) (hu : radius s j ≤ 47000)
    (hg : 1460 ≤ FineGate.Force.spanGap i j) (hi : i ≤ 416)
    (hd : 115 ≤ i-j) (he : i-j ≤ 169)
    (hk : 30 ≤ k) (hf : k < 35) :
    ¬ Necessary p false s i j k m L β ξ c y w :=
  reject hp paid115 high733_ok zone13 hg (by omega) hi hr hu hd he hk
    (show k ≤ 38 from by omega) (show k < 35 from by omega)

theorem test14 (hp : p.σ=5)
    (hr : 36575 ≤ radius s j) (hu : radius s j ≤ 47000)
    (hg : 1460 ≤ FineGate.Force.spanGap i j) (hi : i ≤ 416)
    (hd : 115 ≤ i-j) (he : i-j ≤ 187)
    (hk : 31 ≤ k) (hf : k < 35) :
    ¬ Necessary p false s i j k m L β ξ c y w :=
  reject hp paid115 high733_ok zone14 hg (by omega) hi hr hu hd he hk
    (show k ≤ 38 from by omega) (show k < 35 from by omega)
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid.FirstGrid
end

/- V14NewRapidHighTierResult -/
section
/-! The first sweep on all 31 upper centers. No second-sweep hypothesis. -/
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

open Gain.Rapid.FirstGrid
private theorem p94_538_tier_cap27 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hk : 27 ≤ k) (hn : Necessary p false s i j k m L β ξ c y w) : i ≤ j+191 := by
  by_contra! hi
  have hd : 192 ≤ base i j := by unfold base; omega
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

private theorem p94_538_tier_cap31 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hk : 31 ≤ k) (hn : Necessary p false s i j k m L β ξ c y w) : i ≤ j+187 := by
  by_contra! hi
  have hd : 188 ≤ base i j := by unfold base; omega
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

private theorem p94_538_tier_small {t d h K : ℕ}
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




private theorem p94_538_tier_radius (hs : 93 ≤ s) (hk : 27 ≤ k) (hd : 170 ≤ i-j)
    (hn : Necessary p false s i j k m L β ξ c y w) : 37500 ≤ Gain.Rapid.radius s j := by
  have hj : 170 ≤ j := by
    by_contra! hj
    have hl := Nat.mul_le_mul (show j+1 ≤ 170 by omega) (show j+1 ≤ 170 by omega)
    have hd' : 170 ≤ base i j := by unfold base; omega
    have hb := Nat.mul_le_mul hd' hd'
    have hr := risk_max s j
    have hx := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
    omega
  unfold Gain.Rapid.radius
  omega

private theorem p94_538_tier_low (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w)
    (hk : 27 ≤ k) (hu : k < 30) (hr : 36575 ≤ Gain.Rapid.radius s j)
    (hR : Gain.Rapid.radius s j ≤ 47000) (hi : i ≤ 416) (hd : j+76 ≤ i)
    (hm : i ≤ j+191) : False := by
  have hg := Tight.rise_last hp hc hs hu hn
  by_cases h : i-j ≤ 114
  · exact test0 hp hr hR hg hi (by omega) h hk hu hn
  have hl : 115 ≤ i-j := by omega
  rcases le_or_gt 1560 (spanGap i j) with h₃|h₃
  · rcases le_or_gt 170 (i-j) with ht|ht
    · exact test5 hp (p94_538_tier_radius hs hk ht hn) hR h₃ hi (by omega) (by omega) hk (by omega) hn
    exact test3 hp hr hR (by omega) hi hl (by omega) hk hu hn
  rcases le_or_gt 1400 (spanGap i j) with h₂|h₂
  · have he : i ≤ j+171 := p94_538_tier_small (h:=176) hn h₃ hk (by decide) (by decide)
    rcases le_or_gt (i-j) 170 with ht|ht
    · exact test3 hp hr hR h₂ hi hl ht hk hu hn
    exact test4 hp (p94_538_tier_radius hs hk (by omega) hn) hR h₂ hi (by omega) (by omega) hk hu hn
  rcases le_or_gt 1260 (spanGap i j) with h₁|h₁
  · have he : i ≤ j+152 := p94_538_tier_small (h:=159) hn h₂ hk (by decide) (by decide)
    exact test2 hp hr hR h₁ hi hl (by omega) hk hu hn
  have he : i ≤ j+136 := p94_538_tier_small (h:=144) hn h₁ hk (by decide) (by decide)
  exact test1 hp hr hR hg hi hl (by omega) hk hu hn

private theorem p94_538_tier_high (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w)
    (hk : 30 ≤ k) (hu : k < 35) (hr : 36575 ≤ Gain.Rapid.radius s j)
    (hR : Gain.Rapid.radius s j ≤ 47000) (hi : i ≤ 416) (hd : j+76 ≤ i)
    (hm : i ≤ j+191) : False := by
  have hg := Tight.rise_again hp hc hs hn
  by_cases h₀ : i-j ≤ 90
  · rcases le_or_gt 34 k with ht|ht
    · exact test8 hp hr hR hg hi (by omega) h₀ ht hu hn
    rcases le_or_gt 32 k with he|he
    · exact test7 hp hr hR hg hi (by omega) h₀ he ht hn
    exact test6 hp hr hR hg hi (by omega) h₀ hk he hn
  by_cases h : i-j ≤ 114
  · exact test9 hp hr hR hg hi (by omega) h hk hu hn
  have hl : 115 ≤ i-j := by omega
  rcases lt_or_ge (spanGap i j) 1180 with h₁|h₁
  · have he : i ≤ j+125 := p94_538_tier_small (h:=138) hn h₁ hk (by decide) (by decide)
    exact test10 hp hr hR hg hi hl (by omega) hk hu hn
  rcases lt_or_ge (spanGap i j) 1280 with h₂|h₂
  · have he : i ≤ j+137 := p94_538_tier_small (h:=148) hn h₂ hk (by decide) (by decide)
    exact test11 hp hr hR h₁ hi hl (by omega) hk hu hn
  rcases lt_or_ge (spanGap i j) 1460 with h₃|h₃
  · have he : i ≤ j+158 := p94_538_tier_small (h:=167) hn h₃ hk (by decide) (by decide)
    exact test12 hp hr hR h₂ hi hl (by omega) hk hu hn
  rcases le_or_gt 31 k with h₄|h₄
  · have he := p94_538_tier_cap31 hp hc hs h₄ hn
    exact test14 hp hr hR h₃ hi hl (by omega) h₄ hu hn
  rcases le_or_gt (i-j) 169 with h₅|h₅
  · exact test13 hp hr hR h₃ hi hl h₅ hk hu hn
  have hy : 1560 ≤ spanGap i j := by
    by_contra! hy
    have he : i ≤ j+169 := p94_538_tier_small (h:=178) hn hy hk (by decide) (by decide)
    omega
  exact test5 hp (p94_538_tier_radius hs (by omega) (by omega) hn) hR hy hi
    (by omega) (by omega) (by omega) h₄ hn

theorem tier_risk (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 27 := by
  by_contra! hk
  obtain ⟨hj,_,hd,_,_⟩ := first_geometry hp hc hs hn
  have hu := clear_risk hp hc hs hn
  have he : ∀ t : Fin 124, Calc.Ray.stop t ≤ 224 := by decide +kernel
  have ht : Calc.Ray.stop s ≤ 224 := he ⟨s,hn.indices.1⟩
  have hj' := (Calc.Ray.restrict hp hc hn).trans_le ht
  have hm := p94_538_tier_cap27 hp hc hs hk hn
  have hi : i ≤ 416 := by omega
  have hr : 36575 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius; omega
  have hR : Gain.Rapid.radius s j ≤ 47000 := by
    have hs' := hn.indices.1
    unfold Gain.Rapid.radius
    omega
  rcases le_or_gt 30 k with h|h
  · exact p94_538_tier_high hp hc hs hn h hu hr hR hi hd hm
  exact p94_538_tier_low hp hc hs hn hk h hr hR hi hd hm

theorem upper_first (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : TestOne i j k :=
  (first_iff_risk hp hc hs hn).mpr (tier_risk hp hc hs hn)

theorem tier_candidate (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Ioc (33.25:ℝ) 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.27 ∧ 3.325 ≤ q ∧ u-(a+q) ∈ Ico (1.9:ℝ) 5.625 ∧
      5.805 ≤ u-a-0.2*q ∧ 5.8 ≤ u-leftSignal T (a+q) := by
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


  have row := row_code hb h₄ h₆
  have hy := tier_risk hp row hs' hn
  have hv := hh.vCell.2
  unfold floorV at hv
  have h₀ : (k:ℝ) ≤ 26 := by exact_mod_cast (show k ≤ 26 by omega)
  have hg := Tight.rise_last hp row hs' (by omega) hn
  obtain ⟨_,hq',hd,_,_⟩ := stride_candidate ht hp hk hi ha ho hq hu hc
  refine ⟨by linarith only [hv,h₀],hq',hd,?_,?_⟩
  · unfold spanGap at hg
    have hx : (j:ℝ)+1161 ≤ 5*i := by exact_mod_cast (show j+1161 ≤ 5*i by omega)
    have hD := hh.dCell.1
    have hl := hh.qCell.1
    unfold floorD node at hD
    unfold node at hl
    linarith only [hD,hl,hx]
  have he' := (gap_valid hh hq (show u-a=u-(a+q)+q by ring) hc.gap).1
  have hg' := (span_lower hh.signal.1 hh.offset.2).trans he'
  have h₁ : (1160:ℝ) ≤ spanGap i j := by exact_mod_cast hg
  linarith only [hg',h₁]

def Before93 (p : Parameters) : Prop :=
  ∀ s < 93, ∀ i j k : ℕ, (j,i,k) ∈ cells s true →
    ¬ firstOK i j k → ∀ (m L β ξ c : ℝ), RowCode s m L β ξ c →
    ∀ y w, ¬ Necessary p false s i j k m L β ξ c y w

theorem remaining_iff_before93 (hp : p.σ=5) : Remaining p false ↔ Before93 p := by
  constructor
  · intro h s hs i j k hm hg
    exact h s (by omega) i j k hm hg
  intro h s _ i j k hm hg m L β ξ c hc y w hn
  rcases le_or_gt 93 s with hs|hs
  · exact (show ¬ firstOK i j k from hg) ((first_exact i j k).mpr (upper_first hp hc hs hn))
  exact h s hs i j k hm hg m L β ξ c hc y w hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewRapidHighNextBase -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
set_option maxHeartbeats 22000000
set_option maxRecDepth 36000
set_option Elab.async false
variable {p : Parameters} {s j t : ℕ} {m L β ξ c y : ℝ}

theorem near_bill (hp : p.σ=5) (hs : 87 ≤ s) (hc : RowCode s m L β ξ c)
    (ht : Check s t j) (hy : 0.04*(pt t)^2 ≤ y) :
    bill p (centerLo s) (centerHi s) (node j) (node j+0.025) L ξ c <
      coneMean p (centerLo s+node j) y := by
  have hv : b0 (pt (start s+250)) (pt (trialQ j)) 0=pt (trialV s j 0) := by
    unfold b0 pt start trialQ trialV
    rw [Nat.sub_zero]
    push_cast
    ring
  have hq : pt (trialQ j) = node j + 0.025 := by
    unfold pt trialQ node
    push_cast
    ring
  have h := strong_bill hp ht hv (by norm_num : (0.46:ℝ) ∈ Icc (0:ℝ) 0.46)
  rw [pt_length,pt_high,pt_start,hq,add_sub_cancel_right] at h
  have hx := h.trans_le (floor_cost hp le_rfl (by unfold pt; positivity) hy)
  cases hc <;> first | omega | exact hx

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late

open MeasureTheory ProbabilityTheory Set
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

theorem corner {K d t g : ℕ} (hk : K ≤ k) (hd : d ≤ i-j)
    (hc : 8800+t*t ≤ 400*K+d*d) (he : g+1 ≤ 4*t+5*d)
    (hn : Necessary p false s i j k m L β ξ c y w) (hd' : 0 < d) : g ≤ spanGap i j := by
  have ht : t ≤ j := by
    by_contra! hj
    have hl := Nat.mul_le_mul (show j+1 ≤ t by omega) (show j+1 ≤ t by omega)
    have hb : d ≤ base i j := by unfold base; omega
    have hh := Nat.mul_le_mul hb hb
    have hr := risk_max s j
    have hx := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
    omega
  unfold spanGap
  omega

theorem cap {K d : ℕ} (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 87 ≤ s) (hu : s < 93) (hk : K ≤ k)
    (h₁ : 5450^2 ≤ 250000*K+625*((d+1)*(d+1)))
    (hn : Necessary p false s i j k m L β ξ c y w) : i-j ≤ d := by
  by_contra! hi
  have hd : d+1 ≤ base i j := by unfold base; omega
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
  have ht := adjacent s hs hu j hj (Calc.Ray.restrict hp hc hn)
  have hy := hn.cone
  rw [←cone_cost_mean hp] at hy
  have hx := (near_bill hp hs hc ht (FineGate.RayCap.price hk')).trans_le hy
  linarith only [hx,hn.trial,hn.nonneg]

theorem limit (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 87 ≤ s) (hu : s < 93) (hk : 27 ≤ k) (hd : 126 ≤ i-j)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    35075 ≤ Gain.Rapid.radius s j ∧ Gain.Rapid.radius s j ≤ 39000 ∧
      i ≤ 416 ∧ k < 80 ∧ i-j ≤ 191 := by
  have he : ∀ t : Fin 93, Calc.Ray.stop t ≤ 206 := by decide +kernel
  have hb : Calc.Ray.stop s ≤ 206 := he ⟨s,hu⟩
  have hj' := (Calc.Ray.restrict hp hc hn).trans_le hb
  have hj : 133 ≤ j := by
    by_contra! hj
    have hl := Nat.mul_le_mul (show j+1 ≤ 133 by omega) (show j+1 ≤ 133 by omega)
    have hd' : 126 ≤ base i j := by unfold base;omega
    have hh := Nat.mul_le_mul hd' hd'
    have hr := risk_max s j
    have hx := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
    omega
  have h₀ : k < 80 := by
    by_contra! hk'
    have hh : i-j ≤ 124 := cap hp hc hs hu hk' (by decide) hn
    omega
  have h₁ : i-j ≤ 191 := cap hp hc hs hu hk (by decide) hn
  unfold Gain.Rapid.radius
  omega

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextSmall -/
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
private theorem p94_540_bound27_126 : FirstGrid.Region FirstGrid.band115 high589 27 35075 39000 136 := by decide +kernel
private theorem p94_540_bound27_137 : FirstGrid.Region FirstGrid.band115 high639 27 35075 39000 152 := by decide +kernel
private theorem p94_540_bound27_153 : FirstGrid.Region FirstGrid.band115 high709 27 35075 39000 171 := by decide +kernel
private theorem p94_540_bound27_172 : FirstGrid.Region FirstGrid.band160 high780 27 35075 39000 191 := by decide +kernel

theorem strip27 (hp : p.σ=5) (hk : 27 ≤ k) (hu : k < 30)
    (hr : 35075 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 39000)
    (hi : i ≤ 416) (hd : 126 ≤ i-j) (hd' : i-j ≤ 191)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h136 : i-j ≤ 136
  · have hg : 1160 ≤ spanGap i j := corner (d:=126) (t:=133) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp FirstGrid.paid115 high589_ok p94_540_bound27_126 hg (by omega) hi hr hR
      (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 35 by omega) hn
  by_cases h152 : i-j ≤ 152
  · have hg : 1260 ≤ spanGap i j := corner (d:=137) (t:=144) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp FirstGrid.paid115 high639_ok p94_540_bound27_137 hg (by omega) hi hr hR
      (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 35 by omega) hn
  by_cases h171 : i-j ≤ 171
  · have hg : 1400 ≤ spanGap i j := corner (d:=153) (t:=159) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp FirstGrid.paid115 high709_ok p94_540_bound27_153 hg (by omega) hi hr hR
      (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 35 by omega) hn
  have hg : 1560 ≤ spanGap i j := corner (d:=172) (t:=177) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact FirstGrid.reject hp FirstGrid.paid160 high780_ok p94_540_bound27_172 hg (by omega) hi hr hR
    (show 160 ≤ i-j by omega) (by omega) hk (show k ≤ 30 by omega)
    (show k < 35 by omega) hn

private theorem p94_540_bound30_126 : FirstGrid.Region FirstGrid.band115 high596 30 35075 39000 137 := by decide +kernel
private theorem p94_540_bound30_138 : FirstGrid.Region FirstGrid.band115 high646 30 35075 39000 158 := by decide +kernel
private theorem p94_540_bound30_159 : FirstGrid.Region FirstGrid.band115 high733 30 35075 39000 169 := by decide +kernel
private theorem p94_540_bound30_170 : FirstGrid.Region FirstGrid.band160 high780 30 35075 39000 191 := by decide +kernel

theorem strip30 (hp : p.σ=5) (hk : 30 ≤ k) (hu : k < 31)
    (hr : 35075 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 39000)
    (hi : i ≤ 416) (hd : 126 ≤ i-j) (hd' : i-j ≤ 191)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h137 : i-j ≤ 137
  · have hg : 1180 ≤ spanGap i j := corner (d:=126) (t:=138) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp FirstGrid.paid115 high596_ok p94_540_bound30_126 hg (by omega) hi hr hR
      (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 35 by omega) hn
  by_cases h158 : i-j ≤ 158
  · have hg : 1280 ≤ spanGap i j := corner (d:=138) (t:=149) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp FirstGrid.paid115 high646_ok p94_540_bound30_138 hg (by omega) hi hr hR
      (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 35 by omega) hn
  by_cases h169 : i-j ≤ 169
  · have hg : 1460 ≤ spanGap i j := corner (d:=159) (t:=168) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp FirstGrid.paid115 high733_ok p94_540_bound30_159 hg (by omega) hi hr hR
      (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 38 by omega)
      (show k < 35 by omega) hn
  have hg : 1560 ≤ spanGap i j := corner (d:=170) (t:=179) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact FirstGrid.reject hp FirstGrid.paid160 high780_ok p94_540_bound30_170 hg (by omega) hi hr hR
    (show 160 ≤ i-j by omega) (by omega) hk (show k ≤ 30 by omega)
    (show k < 35 by omega) hn

private theorem p94_540_bound31_126 : FirstGrid.Region FirstGrid.band115 high596 31 35075 39000 137 := by decide +kernel
private theorem p94_540_bound31_138 : FirstGrid.Region FirstGrid.band115 high646 31 35075 39000 158 := by decide +kernel
private theorem p94_540_bound31_159 : FirstGrid.Region FirstGrid.band115 high733 31 35075 39000 169 := by decide +kernel
private theorem p94_540_bound31_170 : FirstGrid.Region FirstGrid.band160 high733 31 35075 39000 191 := by decide +kernel

theorem strip31 (hp : p.σ=5) (hk : 31 ≤ k) (hu : k < 35)
    (hr : 35075 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 39000)
    (hi : i ≤ 416) (hd : 126 ≤ i-j) (hd' : i-j ≤ 191)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h137 : i-j ≤ 137
  · have hg : 1180 ≤ spanGap i j := corner (d:=126) (t:=139) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp FirstGrid.paid115 high596_ok p94_540_bound31_126 hg (by omega) hi hr hR
      (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 35 by omega) hn
  by_cases h158 : i-j ≤ 158
  · have hg : 1280 ≤ spanGap i j := corner (d:=138) (t:=150) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp FirstGrid.paid115 high646_ok p94_540_bound31_138 hg (by omega) hi hr hR
      (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 35 by omega) hn
  by_cases h169 : i-j ≤ 169
  · have hg : 1460 ≤ spanGap i j := corner (d:=159) (t:=169) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp FirstGrid.paid115 high733_ok p94_540_bound31_159 hg (by omega) hi hr hR
      (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 38 by omega)
      (show k < 35 by omega) hn
  have hg : 1460 ≤ spanGap i j := corner (d:=170) (t:=180) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact FirstGrid.reject hp FirstGrid.paid160 high733_ok p94_540_bound31_170 hg (by omega) hi hr hR
    (show 160 ≤ i-j by omega) (by omega) hk (show k ≤ 38 by omega)
    (show k < 35 by omega) hn

private theorem p94_540_bound35_126 : Gain.Rapid.Band high596 35 35075 39000 3150 3325 1229 := by decide +kernel
private theorem p94_540_bound35_134 : Gain.Rapid.Band high596 35 35075 39000 3350 3400 1175 := by decide +kernel
private theorem p94_540_bound35_137 : Gain.Rapid.Band high646 35 35075 39000 3425 3750 1156 := by decide +kernel
private theorem p94_540_bound35_151 : Gain.Rapid.Band high646 35 35075 39000 3775 3875 1073 := by decide +kernel
private theorem p94_540_bound35_156 : Gain.Rapid.Band high736 35 35075 39000 3900 4350 1046 := by decide +kernel
private theorem p94_540_bound35_175 : Gain.Rapid.Band high736 35 35075 39000 4375 4525 954 := by decide +kernel
private theorem p94_540_bound35_182 : Gain.Rapid.Band high736 35 35075 39000 4550 4575 923 := by decide +kernel

theorem strip35 (hp : p.σ=5) (hk : 35 ≤ k) (hu : k < 37)
    (hr : 35075 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 39000)
    (hi : i ≤ 416) (hd : 126 ≤ i-j) (hd' : i-j ≤ 183)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h133 : i-j ≤ 133
  · have hg : 1180 ≤ spanGap i j := corner (d:=126) (t:=145) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high596_ok p94_540_bound35_126 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h136 : i-j ≤ 136
  · have hg : 1180 ≤ spanGap i j := corner (d:=134) (t:=152) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high596_ok p94_540_bound35_134 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h150 : i-j ≤ 150
  · have hg : 1280 ≤ spanGap i j := corner (d:=137) (t:=154) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high646_ok p94_540_bound35_137 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h155 : i-j ≤ 155
  · have hg : 1280 ≤ spanGap i j := corner (d:=151) (t:=167) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high646_ok p94_540_bound35_151 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h174 : i-j ≤ 174
  · have hg : 1460 ≤ spanGap i j := corner (d:=156) (t:=171) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high736_ok p94_540_bound35_156 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h181 : i-j ≤ 181
  · have hg : 1460 ≤ spanGap i j := corner (d:=175) (t:=189) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high736_ok p94_540_bound35_175 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  have hg : 1460 ≤ spanGap i j := corner (d:=182) (t:=195) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp high736_ok p94_540_bound35_182 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 36 by omega) (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextLarge -/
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
private theorem p94_541_bound37_126 : Gain.Rapid.Band high573 37 35075 39000 3150 3325 1286 := by decide +kernel
private theorem p94_541_bound37_134 : Gain.Rapid.Band high573 37 35075 39000 3350 3425 1230 := by decide +kernel
private theorem p94_541_bound37_138 : Gain.Rapid.Band high650 37 35075 39000 3450 3750 1284 := by decide +kernel
private theorem p94_541_bound37_151 : Gain.Rapid.Band high650 37 35075 39000 3775 3900 1201 := by decide +kernel
private theorem p94_541_bound37_157 : Gain.Rapid.Band high733 37 35075 39000 3925 4500 1091 := by decide +kernel

theorem strip37 (hp : p.σ=5) (hk : 37 ≤ k) (hu : k < 39)
    (hr : 35075 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 39000)
    (hi : i ≤ 416) (hd : 126 ≤ i-j) (hd' : i-j ≤ 180)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h133 : i-j ≤ 133
  · have hg : 1140 ≤ spanGap i j := corner (d:=126) (t:=147) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high573_ok p94_541_bound37_126 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h137 : i-j ≤ 137
  · have hg : 1140 ≤ spanGap i j := corner (d:=134) (t:=154) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high573_ok p94_541_bound37_134 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 38 by omega) (by simp) hn
  by_cases h150 : i-j ≤ 150
  · have hg : 1300 ≤ spanGap i j := corner (d:=138) (t:=158) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high650_ok p94_541_bound37_138 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 41 by omega) (by simp) hn
  by_cases h156 : i-j ≤ 156
  · have hg : 1300 ≤ spanGap i j := corner (d:=151) (t:=169) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high650_ok p94_541_bound37_151 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 41 by omega) (by simp) hn
  have hg : 1460 ≤ spanGap i j := corner (d:=157) (t:=175) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp high733_ok p94_541_bound37_157 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 38 by omega) (by simp) hn

private theorem p94_541_bound39_126 : Gain.Rapid.Band high560 39 35075 39000 3150 3300 1370 := by decide +kernel
private theorem p94_541_bound39_133 : Gain.Rapid.Band high640 39 35075 39000 3325 3475 1503 := by decide +kernel
private theorem p94_541_bound39_140 : Gain.Rapid.Band high650 39 35075 39000 3500 4125 1270 := by decide +kernel
private theorem p94_541_bound39_166 : Gain.Rapid.Band high650 39 35075 39000 4150 4400 1116 := by decide +kernel
private theorem p94_541_bound39_177 : Gain.Rapid.Band high650 39 35075 39000 4425 4450 1060 := by decide +kernel

theorem strip39 (hp : p.σ=5) (hk : 39 ≤ k) (hu : k < 42)
    (hr : 35075 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 39000)
    (hi : i ≤ 416) (hd : 126 ≤ i-j) (hd' : i-j ≤ 178)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h132 : i-j ≤ 132
  · have hg : 1120 ≤ spanGap i j := corner (d:=126) (t:=150) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high560_ok p94_541_bound39_126 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 41 by omega) (by simp) hn
  by_cases h139 : i-j ≤ 139
  · have hg : 1280 ≤ spanGap i j := corner (d:=133) (t:=156) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high640_ok p94_541_bound39_133 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 48 by omega) (by simp) hn
  by_cases h165 : i-j ≤ 165
  · have hg : 1300 ≤ spanGap i j := corner (d:=140) (t:=162) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high650_ok p94_541_bound39_140 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 41 by omega) (by simp) hn
  by_cases h176 : i-j ≤ 176
  · have hg : 1300 ≤ spanGap i j := corner (d:=166) (t:=185) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high650_ok p94_541_bound39_166 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 41 by omega) (by simp) hn
  have hg : 1300 ≤ spanGap i j := corner (d:=177) (t:=195) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp high650_ok p94_541_bound39_177 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 41 by omega) (by simp) hn

private theorem p94_541_bound42_126 : Gain.Rapid.Band high550 42 35075 39000 3150 3225 1559 := by decide +kernel
private theorem p94_541_bound42_130 : Gain.Rapid.Band high550 42 35075 39000 3250 3275 1527 := by decide +kernel
private theorem p94_541_bound42_132 : Gain.Rapid.Band high640 42 35075 39000 3300 3950 1511 := by decide +kernel
private theorem p94_541_bound42_159 : Gain.Rapid.Band high640 42 35075 39000 3975 4225 1322 := by decide +kernel
private theorem p94_541_bound42_170 : Gain.Rapid.Band high640 42 35075 39000 4250 4325 1256 := by decide +kernel
private theorem p94_541_bound42_174 : Gain.Rapid.Band high640 42 35075 39000 4350 4375 1234 := by decide +kernel

theorem strip42 (hp : p.σ=5) (hk : 42 ≤ k) (hu : k < 49)
    (hr : 35075 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 39000)
    (hi : i ≤ 416) (hd : 126 ≤ i-j) (hd' : i-j ≤ 175)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h129 : i-j ≤ 129
  · have hg : 1100 ≤ spanGap i j := corner (d:=126) (t:=154) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high550_ok p94_541_bound42_126 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 48 by omega) (by simp) hn
  by_cases h131 : i-j ≤ 131
  · have hg : 1100 ≤ spanGap i j := corner (d:=130) (t:=157) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high550_ok p94_541_bound42_130 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 48 by omega) (by simp) hn
  by_cases h158 : i-j ≤ 158
  · have hg : 1280 ≤ spanGap i j := corner (d:=132) (t:=159) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high640_ok p94_541_bound42_132 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 48 by omega) (by simp) hn
  by_cases h169 : i-j ≤ 169
  · have hg : 1280 ≤ spanGap i j := corner (d:=159) (t:=182) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high640_ok p94_541_bound42_159 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 48 by omega) (by simp) hn
  by_cases h173 : i-j ≤ 173
  · have hg : 1280 ≤ spanGap i j := corner (d:=170) (t:=192) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high640_ok p94_541_bound42_170 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 48 by omega) (by simp) hn
  have hg : 1280 ≤ spanGap i j := corner (d:=174) (t:=195) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp high640_ok p94_541_bound42_174 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 48 by omega) (by simp) hn

private theorem p94_541_bound49_126 : Gain.Rapid.Band high600 49 35075 39000 3150 4000 1843 := by decide +kernel
private theorem p94_541_bound49_161 : Gain.Rapid.Band high600 49 35075 39000 4025 4175 1561 := by decide +kernel

theorem strip49 (hp : p.σ=5) (hk : 49 ≤ k) (hu : k < 60)
    (hr : 35075 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 39000)
    (hi : i ≤ 416) (hd : 126 ≤ i-j) (hd' : i-j ≤ 167)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h160 : i-j ≤ 160
  · have hg : 1200 ≤ spanGap i j := corner (d:=126) (t:=163) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high600_ok p94_541_bound49_126 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 59 by omega) (by simp) hn
  have hg : 1200 ≤ spanGap i j := corner (d:=161) (t:=191) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp high600_ok p94_541_bound49_161 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 59 by omega) (by simp) hn

private theorem p94_541_bound60_126 : Gain.Rapid.Band high50 60 35075 39000 3150 3750 2321 := by decide +kernel
private theorem p94_541_bound60_151 : Gain.Rapid.Band high50 60 35075 39000 3775 3825 2078 := by decide +kernel

theorem strip60 (hp : p.σ=5) (hk : 60 ≤ k) (hu : k < 80)
    (hr : 35075 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 39000)
    (hi : i ≤ 416) (hd : 126 ≤ i-j) (hd' : i-j ≤ 153)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h150 : i-j ≤ 150
  · have hg : 1100 ≤ spanGap i j := corner (d:=126) (t:=176) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high50_ok p94_541_bound60_126 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 79 by omega) (by simp) hn
  have hg : 1100 ≤ spanGap i j := corner (d:=151) (t:=194) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp high50_ok p94_541_bound60_151 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 79 by omega) (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextResult -/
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

theorem risk_of_offset (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 87 ≤ s) (hu : s < 93) (hd : 126 ≤ i-j)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 27 := by
  by_contra! hk
  obtain ⟨hr,hR,hi,h₀,he⟩ := limit hp hc hs hu hk hd hn
  rcases lt_or_ge k 30 with hl|hk27
  · exact strip27 hp (by omega) (by omega) hr hR hi hd he hn
  rcases lt_or_ge k 31 with hl|hk30
  · exact strip30 hp (by omega) (by omega) hr hR hi hd he hn
  rcases lt_or_ge k 35 with hl|hk31
  · exact strip31 hp (by omega) (by omega) hr hR hi hd he hn
  rcases lt_or_ge k 37 with hl|hk35
  · have hd' : i-j ≤ 183 := cap hp hc hs hu (show 35 ≤ k by omega)
      (by decide) hn
    exact strip35 hp (by omega) (by omega) hr hR hi hd hd' hn
  rcases lt_or_ge k 39 with hl|hk37
  · have hd' : i-j ≤ 180 := cap hp hc hs hu (show 37 ≤ k by omega)
      (by decide) hn
    exact strip37 hp (by omega) (by omega) hr hR hi hd hd' hn
  rcases lt_or_ge k 42 with hl|hk39
  · have hd' : i-j ≤ 178 := cap hp hc hs hu (show 39 ≤ k by omega)
      (by decide) hn
    exact strip39 hp (by omega) (by omega) hr hR hi hd hd' hn
  rcases lt_or_ge k 49 with hl|hk42
  · have hd' : i-j ≤ 175 := cap hp hc hs hu (show 42 ≤ k by omega)
      (by decide) hn
    exact strip42 hp (by omega) (by omega) hr hR hi hd hd' hn
  rcases lt_or_ge k 60 with hl|hk49
  · have hd' : i-j ≤ 167 := cap hp hc hs hu (show 49 ≤ k by omega)
      (by decide) hn
    exact strip49 hp (by omega) (by omega) hr hR hi hd hd' hn
  have hd' : i-j ≤ 153 := cap hp hc hs hu (show 60 ≤ k by omega)
    (by decide) hn
  exact strip60 hp (by omega) (by omega) hr hR hi hd hd' hn

theorem long_first (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 87 ≤ s)
    (hd : 126 ≤ i-j) (hn : Necessary p false s i j k m L β ξ c y w) : TestOne i j k := by
  rcases le_or_gt 93 s with ht|ht
  · exact upper_first hp hc ht hn
  have hk := risk_of_offset hp hc hs ht hd hn
  have hg : 66 ≤ j := by
    by_contra! hj'
    have hl := Nat.mul_le_mul (show j+1 ≤ 66 by omega) (show j+1 ≤ 66 by omega)
    have hd' : 126 ≤ base i j := by unfold base; omega
    have hh := Nat.mul_le_mul hd' hd'
    have hr := risk_max s j
    have hx := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
    omega
  exact (first_exact i j k).mp (Tight.first hp hc (Or.inl (by omega)) hg hk hn)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewAtlasSplit -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open Tight Tight.Short GateCount
set_option maxHeartbeats 32000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y v : ℝ}

namespace Tight.Short

theorem low_first_iff {next : Bool} (hp : p.σ=5) (hr : RowCode s m L β ξ c)
    (hj : 66 ≤ j) (hk : k < 27) (hlv : levy i ≤ k)
    (hn : Necessary p next s i j k m L β ξ c y v) :
    TestOne i j k ↔ j+76 ≤ i := by
  constructor
  · intro h
    exact ((first_exact i j k).mpr h).2.2.1
  intro hd
  by_contra hout
  have hf := (clearance_fringe hp hr hj hk hlv hn).mp hout
  rcases hf with h|⟨_,h₁,h₂,_,h₃,h₄⟩
  · omega
  have hs : s < 40 := by
    by_contra! hh
    obtain ⟨_,_,_,hg,_⟩ := outer_position hp hr hh hj hk hn
    unfold spanGap at hg
    omega
  cases hr with
  | short _ =>
    exact Dense.corner hp (by norm_num) (by norm_num) (by norm_num) h₁ h₂ hd h₃ h₄ hk Dense.rows5 hn
  | medium _ =>
    exact Dense.corner hp (by norm_num) (by norm_num) (by norm_num) h₁ h₂ hd h₃ h₄ hk Dense.rows7 hn
  | long _ =>
    exact Dense.corner hp (by norm_num) (by norm_num) (by norm_num) h₁ h₂ hd h₃ h₄ hk Dense.rows10 hn
  | middle _ _ => omega
  | late _ => omega

theorem first_reduced {next : Bool} (hp : p.σ=5) (hr : RowCode s m L β ξ c)
    (hm : (j,i,k) ∈ cells s true) (hn : Necessary p next s i j k m L β ξ c y v) :
    TestOne i j k ↔ k < 27 ∧ j+76 ≤ i := by
  constructor
  · intro he
    have hx := (first_exact i j k).mpr he
    exact ⟨hx.2.2.2.2,hx.2.2.1⟩
  rintro ⟨hk,hd⟩
  have hj := (show 66 ≤ firstJ s by unfold firstJ;split_ifs <;> decide).trans (first_possible hm)
  exact (low_first_iff hp hr hj hk ((Finset.mem_filter.mp hm).2.2.2 rfl) hn).mpr hd
end Tight.Short

namespace Screen

def RiskBlock (p : Parameters) : Prop :=
  ∀ s < 93, ∀ i j k : ℕ, (j,i,k) ∈ cells s true →
    27 ≤ k → (87 ≤ s → i-j < 126) →
    ∀ m L β ξ c, RowCode s m L β ξ c →
    ∀ y v, ¬ Necessary p false s i j k m L β ξ c y v

def TableShortBlock94 (p : Parameters) : Prop :=
  ∀ s < 25, ∀ i j k : ℕ, (j,i,k) ∈ cells s true →
    k < 27 → 93 ≤ j → j ≤ 143 → j+61 ≤ i → i < j+76 → 812 ≤ spanGap i j →
    (k < 22 → j+70 ≤ i ∧ 857 ≤ spanGap i j) →
    ∀ m L β ξ c, RowCode s m L β ξ c → ¬ Tight.Short.Sector s m →
    ∀ y v, ¬ Necessary p false s i j k m L β ξ c y v

theorem remaining_iff_split (hp : p.σ=5) :
    Remaining p false ↔ RiskBlock p ∧ TableShortBlock94 p := by
  rw [remaining_iff_before93 hp]
  constructor
  · intro h
    constructor
    · intro s hs i j k hm hk _ m L β ξ c hr y v
      exact h s hs i j k hm (fun hf => (not_lt_of_ge hk) hf.2.2.2.2) m L β ξ c hr y v
    intro s hs i j k hm _ _ _ _ hd _ _ m L β ξ c hr _ y v
    exact h s (by omega) i j k hm (fun hf => (not_le_of_gt hd) hf.2.2.1) m L β ξ c hr y v
  rintro ⟨hR,hS⟩ s hs i j k hm hx m L β ξ c hr y v hn
  have hf : ¬ TestOne i j k := fun h => hx ((first_exact i j k).mpr h)
  rcases le_or_gt 27 k with hk|hk
  · refine hR s hs i j k hm hk (fun ht => ?_) m L β ξ c hr y v hn
    by_contra! hh
    exact hf (Below.long_first hp hr ht hh hn)
  have hj := (show 66 ≤ firstJ s by unfold firstJ;split_ifs <;> decide).trans (first_possible hm)
  have hlv : levy i ≤ k := (Finset.mem_filter.mp hm).2.2.2 rfl
  have hd : i < j+76 := lt_of_not_ge (fun h => hf ((low_first_iff hp hr hj hk hlv hn).mpr h))
  have he : ¬ Tight.Short.Sector s m := fun h => (not_le_of_gt hd) (sector_position hp hr h hj hk hn).1
  have hs' : s < 25 := lt_of_not_ge fun h => he (Or.inl h)
  obtain ⟨⟨hj',hl,hg,hL⟩,_⟩ := clearance_position hp hr hj hk hlv hn
  have hu : j ≤ 143 := (Entry30.rectangle hj hk hn (by omega)).2
  exact hS s hs' i j k hm hk hj' hu hl hd hg hL m L β ξ c hr he y v hn

end Screen
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewAtlasProfile -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open Tight Tight.Short GateCount
set_option maxHeartbeats 42000000
set_option maxRecDepth 44000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y v : ℝ}

def Profile (i j k : ℕ) :=
  20 ≤ k ∧
  (k = 20 → 130 ≤ j ∧ j+74 ≤ i ∧ 880 ≤ spanGap i j) ∧
  (k = 21 → 128 ≤ j ∧ j+72 ≤ i ∧ 880 ≤ spanGap i j) ∧
  (k = 22 → 125 ≤ j ∧ j+70 ≤ i ∧ 860 ≤ spanGap i j) ∧
  (k = 23 → 123 ≤ j ∧ j+68 ≤ i ∧ 860 ≤ spanGap i j) ∧
  (k = 24 → 120 ≤ j ∧ j+66 ≤ i ∧ 840 ≤ spanGap i j) ∧
  (k = 25 → 118 ≤ j ∧ j+63 ≤ i ∧ 840 ≤ spanGap i j) ∧
  (k = 26 → 116 ≤ j ∧ j+61 ≤ i ∧ 820 ≤ spanGap i j)

theorem profile_of_mark (h : Chart.ask i j ≤ k) : Profile i j k := by
  unfold Chart.ask at h
  unfold Profile
  split_ifs at h <;> omega

theorem short_profile (hp : p.σ=5) (hr : RowCode s m L β ξ c)
    (hs : s < 25) (hj : 93 ≤ j) (hu : j ≤ 143) (hi : j+61 ≤ i) (hl : i < j+76)
    (hg : 812 ≤ spanGap i j) (hv : k < 22 → j+70 ≤ i ∧ 857 ≤ spanGap i j)
    (hn : Necessary p false s i j k m L β ξ c y v) : Profile i j k := by
  apply profile_of_mark
  cases hr with
  | short _ => exact Chart.minimum hp (by norm_num) (by norm_num) (by norm_num) hj hu hi hl hg hv Chart.line5 hn
  | medium _ => exact Chart.minimum hp (by norm_num) (by norm_num) (by norm_num) hj hu hi hl hg hv Chart.line7 hn
  | long _ => exact Chart.minimum hp (by norm_num) (by norm_num) (by norm_num) hj hu hi hl hg hv Chart.line10 hn
  | middle _ _ => omega
  | late _ => omega

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasFareQ20Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.FareQ20
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_550_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.FareQ20
end

/- V14NewAtlasFareQ21Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.FareQ21
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_556_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.FareQ21
end
