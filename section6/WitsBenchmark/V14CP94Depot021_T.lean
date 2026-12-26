/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP94Depot020_T
public import WitsBenchmark.BP_V14CP94Depot007_M

@[expose] public section

/- V14NewRapidHigh58Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High58
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_372_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High58
end

/- V14NewRapidHigh58 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_373_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high58 : Quote := ⟨55,104,40,922337203685477632,419585101993050045,748,350,82,84561290617129172992⟩
theorem high58_ok : Good high58 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_373_use_entries (q:=high58) (h:=710) (by decide +kernel) Acc.High58.trialOK_here Acc.High58.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewRapidHighRange -/
section
/-! The first round on closed bands of large risk. The only numerical
checks are at rectangle corners, using monotonicity of the tail bounds. -/
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 24000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem p94_374_bound50_0 : Band high50 65 23000 47000 0 1225 4473 := by decide +kernel
private theorem p94_374_bound50_1 : Band high50 65 23000 47000 1225 2300 3412 := by decide +kernel
private theorem p94_374_bound50_2 : Band high50 65 23000 47000 2300 2975 2729 := by decide +kernel
private theorem p94_374_bound50_3 : Band high50 65 23000 47000 2975 3300 2397 := by decide +kernel
private theorem p94_374_bound50_4 : Band high50 65 25500 47000 3300 3575 2258 := by decide +kernel
private theorem p94_374_bound50_5 : Band high50 65 28000 47000 3575 3750 2151 := by decide +kernel
private theorem p94_374_bound50_6 : Band high50 65 30500 47000 3750 4000 2087 := by decide +kernel
private theorem p94_374_bound50_7 : Band high50 65 35500 47000 4000 4250 2001 := by decide +kernel
private theorem p94_374_bound50_8 : Band high50 65 38000 47000 4250 4525 1920 := by decide +kernel
private theorem p94_374_bound50_9 : Band high50 65 38000 47000 4525 4550 1838 := by decide +kernel

theorem wide65 (hp : p.σ=5) (hr : 23000 ≤ radius s j)
    (hg : 1100 ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hd : i ≤ j+182)
    (hr0 : j+132 < i → 25500 ≤ radius s j)
    (hr1 : j+143 < i → 28000 ≤ radius s j)
    (hr2 : j+150 < i → 30500 ≤ radius s j)
    (hr3 : j+160 < i → 35500 ≤ radius s j)
    (hr4 : j+170 < i → 38000 ≤ radius s j)
    (hk : 65 ≤ k) (hu : k < 80) :
    ¬ Necessary p false s i j k m L β ξ c y w := by
  intro hn
  have hs := hn.indices.1
  have hj := hn.indices.2.2.2.2.1
  have hR : radius s j ≤ 47000 := by unfold radius; omega
  have hg' : 20*high50.m ≤ FineGate.Force.spanGap i j := hg
  have hi : i ≤ 416 := by omega
  have hk' : k ≤ high50.k := Nat.le_of_lt_succ hu
  by_cases h0 : i ≤ j+49
  · exact exclude hp high50_ok p94_374_bound50_0 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h1 : i ≤ j+92
  · exact exclude hp high50_ok p94_374_bound50_1 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h2 : i ≤ j+119
  · exact exclude hp high50_ok p94_374_bound50_2 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h3 : i ≤ j+132
  · exact exclude hp high50_ok p94_374_bound50_3 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h4 : i ≤ j+143
  · exact exclude hp high50_ok p94_374_bound50_4 hg' hij hi (hr0 (by omega)) hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h5 : i ≤ j+150
  · exact exclude hp high50_ok p94_374_bound50_5 hg' hij hi (hr1 (by omega)) hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h6 : i ≤ j+160
  · exact exclude hp high50_ok p94_374_bound50_6 hg' hij hi (hr2 (by omega)) hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h7 : i ≤ j+170
  · exact exclude hp high50_ok p94_374_bound50_7 hg' hij hi (hr3 (by omega)) hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h8 : i ≤ j+181
  · exact exclude hp high50_ok p94_374_bound50_8 hg' hij hi (hr4 (by omega)) hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  exact exclude hp high50_ok p94_374_bound50_9 hg' hij hi (hr4 (by omega)) hR
    (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn

private theorem p94_374_bound58_0 : Band high58 80 23000 47000 0 1675 5124 := by decide +kernel
private theorem p94_374_bound58_1 : Band high58 80 23000 47000 1675 3100 3716 := by decide +kernel
private theorem p94_374_bound58_2 : Band high58 80 23000 47000 3100 3925 2889 := by decide +kernel
private theorem p94_374_bound58_3 : Band high58 80 23000 47000 3925 4150 2530 := by decide +kernel

theorem wide80 (hp : p.σ=5) (hr : 23000 ≤ radius s j)
    (hg : 1100 ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hd : i ≤ j+166)
    (hk : 80 ≤ k) (hu : k < 105) :
    ¬ Necessary p false s i j k m L β ξ c y w := by
  intro hn
  have hs := hn.indices.1
  have hj := hn.indices.2.2.2.2.1
  have hR : radius s j ≤ 47000 := by unfold radius; omega
  have hg' : 20*high58.m ≤ FineGate.Force.spanGap i j := hg
  have hi : i ≤ 416 := by omega
  have hk' : k ≤ high58.k := Nat.le_of_lt_succ hu
  by_cases h0 : i ≤ j+67
  · exact exclude hp high58_ok p94_374_bound58_0 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h1 : i ≤ j+124
  · exact exclude hp high58_ok p94_374_bound58_1 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h2 : i ≤ j+157
  · exact exclude hp high58_ok p94_374_bound58_2 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  exact exclude hp high58_ok p94_374_bound58_3 hg' hij hi hr hR
    (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn

private theorem p94_374_bound147_0 : Band high147 105 23000 47000 0 1525 6083 := by decide +kernel
private theorem p94_374_bound147_1 : Band high147 105 23000 47000 1525 2850 4747 := by decide +kernel
private theorem p94_374_bound147_2 : Band high147 105 23000 47000 2850 3300 3868 := by decide +kernel

theorem wide105 (hp : p.σ=5) (hr : 23000 ≤ radius s j)
    (hg : 1000 ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hd : i ≤ j+132)
    (hk : 105 ≤ k) (hu : k < 148) :
    ¬ Necessary p false s i j k m L β ξ c y w := by
  intro hn
  have hs := hn.indices.1
  have hj := hn.indices.2.2.2.2.1
  have hR : radius s j ≤ 47000 := by unfold radius; omega
  have hg' : 20*high147.m ≤ FineGate.Force.spanGap i j := hg
  have hi : i ≤ 416 := by omega
  have hk' : k ≤ high147.k := Nat.le_of_lt_succ hu
  by_cases h0 : i ≤ j+61
  · exact exclude hp high147_ok p94_374_bound147_0 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h1 : i ≤ j+114
  · exact exclude hp high147_ok p94_374_bound147_1 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  exact exclude hp high147_ok p94_374_bound147_2 hg' hij hi hr hR
    (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
open Wits.Gaussian.V14.Geo.OuterTrial.Gain
end

/- V14NewRapidHigh51Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High51
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_380_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High51
end

/- V14NewRapidHigh51 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_381_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high51 : Quote := ⟨50,79,40,1014570924054025344,389379605314763553,756,348,82,80437187808765722624⟩
theorem high51_ok : Good high51 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_381_use_entries (q:=high51) (h:=710) (by decide +kernel) Acc.High51.trialOK_here Acc.High51.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewRapidHigh104Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High104
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_387_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High104
end

/- V14NewRapidHigh104 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_388_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high104 : Quote := ⟨50,104,40,991512493961888384,587598167653287951,770,354,86,93454679184974266368⟩
theorem high104_ok : Good high104 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_388_use_entries (q:=high104) (h:=730) (by decide +kernel) Acc.High104.trialOK_here Acc.High104.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewRapidHighExtra -/
section
/-! The first round on closed bands of large risk. The only numerical
checks are at rectangle corners, using monotonicity of the tail bounds. -/
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 24000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem p94_389_bound51_0 : Band high51 65 23000 47000 0 725 4473 := by decide +kernel
private theorem p94_389_bound51_1 : Band high51 65 23000 47000 725 1400 3806 := by decide +kernel
private theorem p94_389_bound51_2 : Band high51 65 23000 47000 1400 1925 3287 := by decide +kernel
private theorem p94_389_bound51_3 : Band high51 65 23000 47000 1925 2275 2944 := by decide +kernel
private theorem p94_389_bound51_4 : Band high51 65 23000 47000 2275 2350 2743 := by decide +kernel

theorem short65 (hp : p.σ=5) (hr : 23000 ≤ radius s j)
    (hg : 1000 ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hd : i ≤ j+94)
    (hk : 65 ≤ k) (hu : k < 80) :
    ¬ Necessary p false s i j k m L β ξ c y w := by
  intro hn
  have hs := hn.indices.1
  have hj := hn.indices.2.2.2.2.1
  have hR : radius s j ≤ 47000 := by unfold radius; omega
  have hg' : 20*high51.m ≤ FineGate.Force.spanGap i j := hg
  have hi : i ≤ 416 := by omega
  have hk' : k ≤ high51.k := Nat.le_of_lt_succ hu
  by_cases h0 : i ≤ j+29
  · exact exclude hp high51_ok p94_389_bound51_0 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h1 : i ≤ j+56
  · exact exclude hp high51_ok p94_389_bound51_1 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h2 : i ≤ j+77
  · exact exclude hp high51_ok p94_389_bound51_2 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h3 : i ≤ j+91
  · exact exclude hp high51_ok p94_389_bound51_3 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  exact exclude hp high51_ok p94_389_bound51_4 hg' hij hi hr hR
    (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn

private theorem p94_389_bound104_0 : Band high104 80 23000 47000 0 1075 5124 := by decide +kernel
private theorem p94_389_bound104_1 : Band high104 80 23000 47000 1075 2025 4161 := by decide +kernel
private theorem p94_389_bound104_2 : Band high104 80 23000 47000 2025 2350 3485 := by decide +kernel

theorem short80 (hp : p.σ=5) (hr : 23000 ≤ radius s j)
    (hg : 1000 ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hd : i ≤ j+94)
    (hk : 80 ≤ k) (hu : k < 105) :
    ¬ Necessary p false s i j k m L β ξ c y w := by
  intro hn
  have hs := hn.indices.1
  have hj := hn.indices.2.2.2.2.1
  have hR : radius s j ≤ 47000 := by unfold radius; omega
  have hg' : 20*high104.m ≤ FineGate.Force.spanGap i j := hg
  have hi : i ≤ 416 := by omega
  have hk' : k ≤ high104.k := Nat.le_of_lt_succ hu
  by_cases h0 : i ≤ j+43
  · exact exclude hp high104_ok p94_389_bound104_0 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  by_cases h1 : i ≤ j+81
  · exact exclude hp high104_ok p94_389_bound104_1 hg' hij hi hr hR
      (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn
  exact exclude hp high104_ok p94_389_bound104_2 hg' hij hi hr hR
    (by unfold width; omega) (by unfold width; omega) hk hk' (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
open Wits.Gaussian.V14.Geo.OuterTrial.Gain
end

/- V14NewRapidHighDrop -/
section

/-! Uniform consequences of the gain comparison in the high-risk region.
The last theorem concerns genuine policy candidates, without certificate
hypotheses or tabular assumptions. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near PacketEstimate
open FineGate GateCount FineGate.Force FineGate.Force.Curved
set_option maxHeartbeats 18000000
set_option maxRecDepth 38000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
variable {T : ℝ → ℝ} {a r q u : ℝ}

private theorem p94_390_offset_of_small {t d h K : ℕ}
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

theorem span_small (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hk : 65 ≤ k) (hn : Necessary p false s i j k m L β ξ c y w) : spanGap i j < 1000 := by
  have hr := outer_range hp hc hs hk hn
  by_contra! hg
  have hij : j ≤ i := by
    have hj := hr.offset.2
    unfold spanGap at hg
    omega
  rcases le_or_gt 105 k with hu|hu
  · exact wide105 hp hr.start hg hij (hr.third hu) hu hr.risk hn
  have hg' : spanGap i j < 1100 := by
    by_contra! h
    rcases le_or_gt 80 k with hv|hv
    · exact wide80 hp hr.start h hij (hr.second hv) hv hu hn
    exact wide65 hp hr.start h hij hr.first hr.step0 hr.step1 hr.step2 hr.step3 hr.step4 hk hv hn
  have hd : i ≤ j+94 := p94_390_offset_of_small (h:=157) hn hg' hk (by decide) (by decide)
  rcases le_or_gt 80 k with hv|hv
  · exact short80 hp hr.start hg hij hd hv hu hn
  exact short65 hp hr.start hg hij hd hk hv hn

theorem high_bounds (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hk : 65 ≤ k) (hn : Necessary p false s i j k m L β ξ c y w) :
    spanGap i j < 1000 ∧ 131 ≤ j ∧ j < 224 ∧ k < 148 ∧ i ≤ j+78 ∧
      (80 ≤ k → i ≤ j+67) ∧ (105 ≤ k → i ≤ j+49) := by
  have hr := outer_range hp hc hs hk hn
  have hg := span_small hp hc hs hk hn
  exact ⟨hg,hr.offset.1,hr.offset.2,hr.risk,
    p94_390_offset_of_small (h:=152) hn hg hk (by decide) (by decide),
    fun h => p94_390_offset_of_small (h:=166) hn hg h (by decide) (by decide),
    fun h => p94_390_offset_of_small (h:=188) hn hg h (by decide) (by decide)⟩

theorem high_candidate (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u)
    (hv : 0.65 ≤ R (p.fit T) u) :
    let V := R (p.fit T) u
    let D := u-(a+q)
    q ∈ Ico (3.275:ℝ) 5.60 ∧ V < 1.48 ∧ u-a-0.2*q < 5.045 ∧ D < 1.975 ∧
      (0.80 ≤ V → D < 1.70) ∧ (1.05 ≤ V → D < 1.25) := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [ha.1] : 10 ≤ a) ha.2
  have hs' : 40 ≤ s := le_of_not_gt (fun ht' => not_lt_of_ge ha.1 (h₄.mp ht'))
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  have hm := automatic_marks hi (by linarith only [ha.1])
  have hn := necessary ht hp hk hi ho hs he hb h₆ hm hq hu hc hh (next:=false) (by simp)
  have hv' := hh.vCell.2
  unfold floorV at hv'
  have hvt {n : ℕ} (h : (n:ℝ)/100 ≤ R (p.fit T) u) : n ≤ k := by
    have h' : (n:ℝ) < (k:ℝ)+1 := by linarith only [hv',h]
    exact Nat.le_of_lt_succ (by exact_mod_cast h')
  obtain ⟨hg,hl,hr,h₁,h₂,h₃,h₅⟩ := high_bounds hp (row_code hb h₄ h₆) hs'
    (hvt (n:=65) (by norm_num at hv ⊢; exact hv)) hn
  unfold spanGap at hg
  have hgap : 5*(i:ℝ) ≤ 1000+j := by exact_mod_cast (show 5*i ≤ 1000+j by omega)
  have hd := hh.dCell.2
  have hl' := hh.qCell.1
  have hr' := hh.qCell.2
  unfold floorD node at hd
  unfold node at hl' hr'
  have hx : (131:ℝ) ≤ j := by exact_mod_cast hl
  have hz : (j:ℝ) ≤ 223 := by exact_mod_cast (show j ≤ 223 by omega)
  have hy : (k:ℝ) ≤ 147 := by exact_mod_cast (show k ≤ 147 by omega)
  have hm' : (i:ℝ) ≤ (j:ℝ)+78 := by exact_mod_cast h₂
  refine ⟨⟨by linarith only [hl',hx],by linarith only [hr',hz]⟩,by linarith only [hv',hy],
    by linarith only [hd,hr',hgap],by linarith only [hd,hm'],?_,?_⟩
  · intro h
    have h₇ := h₃ (hvt (n:=80) (by norm_num at h ⊢; exact h))
    have h₈ : (i:ℝ) ≤ (j:ℝ)+67 := by exact_mod_cast h₇
    linarith only [hd,h₈]
  intro h
  have h₇ := h₅ (hvt (n:=105) (by norm_num at h ⊢; exact h))
  have h₈ : (i:ℝ) ≤ (j:ℝ)+49 := by exact_mod_cast h₇
  linarith only [hd,h₈]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
open Wits.Gaussian.V14.Geo.OuterTrial.Gain
end
end

/- V14NewRapidHighPressure -/
section
/-! The upper effort bound and pressure cannot both hold on the
short signed-gap range at the last centers. No gain hypothesis is used. -/
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}

private theorem p94_391_tile (hc : RowCode s m L β ξ c)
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

private theorem p94_391_small_stop : ∀ t : Fin 97, Calc.Ray.stop t ≤ 212 := by decide +kernel

private theorem p94_391_tile131 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 93 ≤ s) (hj : 131 ≤ j) (hh : j ≤ 147) (hd : j ≤ i+15) (hg : spanGap i j < 1000)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=77) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg
  by_cases h132 : i ≤ 132
  · exact p94_391_tile (l:=116) (u:=132) (K:=77) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h188 : i ≤ 188
  · exact p94_391_tile (l:=133) (u:=188) (K:=77) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h220 : i ≤ 220
  · exact p94_391_tile (l:=189) (u:=220) (K:=73) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact p94_391_tile (l:=221) (u:=229) (K:=64) hc hm (by decide) hb
    (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_391_tile148 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 93 ≤ s) (hj : 148 ≤ j) (hh : j ≤ 167) (hd : j ≤ i+15) (hg : spanGap i j < 1000)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=83) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg
  by_cases h183 : i ≤ 183
  · exact p94_391_tile (l:=133) (u:=183) (K:=93) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h216 : i ≤ 216
  · exact p94_391_tile (l:=184) (u:=216) (K:=92) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h228 : i ≤ 228
  · exact p94_391_tile (l:=217) (u:=228) (K:=87) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact p94_391_tile (l:=229) (u:=233) (K:=83) hc hm (by decide) hb
    (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_391_tile168 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 93 ≤ s) (hj : 168 ≤ j) (hh : j ≤ 183) (hd : j ≤ i+15) (hg : spanGap i j < 1000)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=91) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg
  by_cases h202 : i ≤ 202
  · exact p94_391_tile (l:=153) (u:=202) (K:=107) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h225 : i ≤ 225
  · exact p94_391_tile (l:=203) (u:=225) (K:=106) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h233 : i ≤ 233
  · exact p94_391_tile (l:=226) (u:=233) (K:=103) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact p94_391_tile (l:=234) (u:=236) (K:=101) hc hm (by decide) hb
    (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_391_tile184 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 93 ≤ s) (hj : 184 ≤ j) (hh : j ≤ 191) (hd : j ≤ i+15) (hg : spanGap i j < 1000)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=97) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg
  by_cases h213 : i ≤ 213
  · exact p94_391_tile (l:=169) (u:=213) (K:=115) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h232 : i ≤ 232
  · exact p94_391_tile (l:=214) (u:=232) (K:=113) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact p94_391_tile (l:=233) (u:=238) (K:=110) hc hm (by decide) hb
    (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_391_tile192 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 93 ≤ s) (hj : 192 ≤ j) (hh : j ≤ 198) (hd : j ≤ i+15) (hg : spanGap i j < 1000)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=100) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg
  by_cases h218 : i ≤ 218
  · exact p94_391_tile (l:=177) (u:=218) (K:=122) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h234 : i ≤ 234
  · exact p94_391_tile (l:=219) (u:=234) (K:=120) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact p94_391_tile (l:=235) (u:=239) (K:=118) hc hm (by decide) hb
    (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_391_tile199 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 93 ≤ s) (hj : 199 ≤ j) (hh : j ≤ 204) (hd : j ≤ i+15) (hg : spanGap i j < 1000)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=103) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg
  by_cases h221 : i ≤ 221
  · exact p94_391_tile (l:=184) (u:=221) (K:=128) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h235 : i ≤ 235
  · exact p94_391_tile (l:=222) (u:=235) (K:=127) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact p94_391_tile (l:=236) (u:=240) (K:=125) hc hm (by decide) hb
    (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_391_tile205 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 93 ≤ s) (hj : 205 ≤ j) (hh : j ≤ 208) (hd : j ≤ i+15) (hg : spanGap i j < 1000)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=105) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg
  by_cases h224 : i ≤ 224
  · exact p94_391_tile (l:=190) (u:=224) (K:=132) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h237 : i ≤ 237
  · exact p94_391_tile (l:=225) (u:=237) (K:=131) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact p94_391_tile (l:=238) (u:=241) (K:=129) hc hm (by decide) hb
    (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_391_tile209 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 93 ≤ s) (hj : 209 ≤ j) (hh : j ≤ 209) (hd : j ≤ i+15) (hg : spanGap i j < 1000)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=106) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg
  by_cases h227 : i ≤ 227
  · exact p94_391_tile (l:=194) (u:=227) (K:=133) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h238 : i ≤ 238
  · exact p94_391_tile (l:=228) (u:=238) (K:=132) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact p94_391_tile (l:=239) (u:=241) (K:=130) hc hm (by decide) hb
    (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_391_tile210 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 93 ≤ s) (hj : 210 ≤ j) (hh : j ≤ 211) (hd : j ≤ i+15) (hg : spanGap i j < 1000)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=107) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg
  by_cases h227 : i ≤ 227
  · exact p94_391_tile (l:=195) (u:=227) (K:=135) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h239 : i ≤ 239
  · exact p94_391_tile (l:=228) (u:=239) (K:=134) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact p94_391_tile (l:=240) (u:=242) (K:=133) hc hm (by decide) hb
    (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_391_tile212 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 97 ≤ s) (hj : 212 ≤ j) (hh : j ≤ 219) (hd : j ≤ i+15) (hg : spanGap i j < 1000)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=111) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg
  by_cases h229 : i ≤ 229
  · exact p94_391_tile (l:=197) (u:=229) (K:=143) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h240 : i ≤ 240
  · exact p94_391_tile (l:=230) (u:=240) (K:=143) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact p94_391_tile (l:=241) (u:=243) (K:=142) hc hm (by decide) hb
    (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_391_tile220 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 97 ≤ s) (hj : 220 ≤ j) (hh : j ≤ 223) (hd : j ≤ i+15) (hg : spanGap i j < 1000)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=114) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  unfold spanGap at hg
  by_cases h233 : i ≤ 233
  · exact p94_391_tile (l:=205) (u:=233) (K:=148) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h243 : i ≤ 243
  · exact p94_391_tile (l:=234) (u:=243) (K:=148) hc hm (by decide) hb
      (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact p94_391_tile (l:=244) (u:=244) (K:=147) hc hm (by decide) hb
    (by decide) (by omega) (by omega) hh (by decide) (by decide +kernel) hn

theorem end_pressure (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 131 ≤ j) (hh : j < 224) (hd : j ≤ i+15)
    (hn : Necessary p next s i j k m L β ξ c y w) : 1000 ≤ spanGap i j := by
  by_contra! hg
  by_cases h147 : j ≤ 147
  · exact p94_391_tile131 hp hc hs (by omega) h147 hd hg hn
  by_cases h167 : j ≤ 167
  · exact p94_391_tile148 hp hc hs (by omega) h167 hd hg hn
  by_cases h183 : j ≤ 183
  · exact p94_391_tile168 hp hc hs (by omega) h183 hd hg hn
  by_cases h191 : j ≤ 191
  · exact p94_391_tile184 hp hc hs (by omega) h191 hd hg hn
  by_cases h198 : j ≤ 198
  · exact p94_391_tile192 hp hc hs (by omega) h198 hd hg hn
  by_cases h204 : j ≤ 204
  · exact p94_391_tile199 hp hc hs (by omega) h204 hd hg hn
  by_cases h208 : j ≤ 208
  · exact p94_391_tile205 hp hc hs (by omega) h208 hd hg hn
  by_cases h209 : j ≤ 209
  · exact p94_391_tile209 hp hc hs (by omega) h209 hd hg hn
  by_cases h211 : j ≤ 211
  · exact p94_391_tile210 hp hc hs (by omega) h211 hd hg hn
  have hs' : 97 ≤ s := by
    by_contra! h
    have hu : Calc.Ray.stop s ≤ 212 := p94_391_small_stop ⟨s,h⟩
    have ht := Calc.Ray.restrict hp hc hn
    omega
  by_cases h219 : j ≤ 219
  · exact p94_391_tile212 hp hc hs' (by omega) h219 hd hg hn
  exact p94_391_tile220 hp hc hs' (by omega) (by omega) hd hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end

/- V14NewRapidHighResult -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near PacketEstimate
open Gain.Rapid
set_option maxHeartbeats 18000000
set_option maxRecDepth 38000
set_option Elab.async false
variable {p : Parameters} {s i j k b : ℕ} {m L β ξ c y w : ℝ}
variable {T : ℝ → ℝ} {a r q u : ℝ} {next : Bool}

def retention (s i j k : ℕ) : Prop :=
  40 ≤ s → 65 ≤ k → spanGap i j < 1000 ∧ 131 ≤ j ∧ j < 224 ∧ k < 148 ∧
    i ≤ j+78 ∧ (80 ≤ k → i ≤ j+67) ∧ (105 ≤ k → i ≤ j+49) ∧ (93 ≤ s → i+15 < j)

instance (s i j k : ℕ) : Decidable (retention s i j k) := by
  unfold retention
  infer_instance

theorem retained (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hn : Necessary p false s i j k m L β ξ c y w) : retention s i j k := by
  intro hs hk
  obtain ⟨hg,h₁,h₂,h₃,h₄,h₅,h₆⟩ := high_bounds hp hc hs hk hn
  exact ⟨hg,h₁,h₂,h₃,h₄,h₅,h₆,fun h => lt_of_not_ge fun hd =>
    not_le.mpr hg (Tight.end_pressure hp hc h h₁ h₂ hd hn)⟩

def earlyKey (next : Bool) (s b i j k : ℕ) : Prop :=
  Key next s b i j k ∧ (next = false → retention s i j k)

instance (next : Bool) (s b i j k : ℕ) : Decidable (earlyKey next s b i j k) := by
  unfold earlyKey
  infer_instance

def Refined (p : Parameters) (next : Bool) : Prop :=
  ∀ (s : Fin 124) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 160),
    earlyKey next s b i j k → ¬ check p next s b i j k

theorem remaining_iff_refined (hp : p.σ=5) : Remaining p next ↔ Refined p next := by
  rw [remaining_iff_final hp]
  constructor
  · exact fun h s b i j k h₀ => h s b i j k h₀.1
  intro h s b i j k h₀ he
  refine h s b i j k ⟨h₀,?_⟩ he
  intro hx
  subst next
  obtain ⟨_,_,hn⟩ := Settle.restore he
  exact retained hp (pack h₀.2.1) hn

theorem late_risk (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Ioc (33.25:ℝ) 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u)
    (hd : -0.375 ≤ u-(a+q)) : R (p.fit T) u < 0.65 := by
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
  have hd' := hh.dCell.2
  unfold floorD node at hd'
  have hij : (j:ℝ) < (i:ℝ)+16 := by linarith only [hd',hd]
  have hij' : j < i+16 := by exact_mod_cast hij
  have hv' := hh.vCell.2
  unfold floorV at hv'
  by_contra! hv
  have h₀ : (64:ℝ) < k := by linarith only [hv,hv']
  have h₁ : 64 < k := by exact_mod_cast h₀
  have h₂ := retained hp (row_code hb h₄ h₆) hn (by omega) (by omega)
  have h₃ := h₂.2.2.2.2.2.2.2 hs'
  omega

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewRapidHighBeyond93 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem p94_393_line93_194 : Range (Check 93 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_393_line93_200 : Range (Check 93 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_393_line93_206 : Range (Check 93 5450) 206 207 := fromFin (by decide +kernel)
private theorem p94_393_pass93 : Beyond 93 := beyond (b:=207) (by decide) (appendRange (appendRange p94_393_line93_194 p94_393_line93_200) p94_393_line93_206)

private theorem p94_393_line94_194 : Range (Check 94 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_393_line94_200 : Range (Check 94 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_393_line94_206 : Range (Check 94 5450) 206 207 := fromFin (by decide +kernel)
private theorem p94_393_pass94 : Beyond 94 := beyond (b:=207) (by decide) (appendRange (appendRange p94_393_line94_194 p94_393_line94_200) p94_393_line94_206)

private theorem p94_393_line95_194 : Range (Check 95 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_393_line95_200 : Range (Check 95 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_393_line95_206 : Range (Check 95 5450) 206 207 := fromFin (by decide +kernel)
private theorem p94_393_pass95 : Beyond 95 := beyond (b:=207) (by decide) (appendRange (appendRange p94_393_line95_194 p94_393_line95_200) p94_393_line95_206)

private theorem p94_393_line96_194 : Range (Check 96 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_393_line96_200 : Range (Check 96 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_393_line96_206 : Range (Check 96 5450) 206 211 := fromFin (by decide +kernel)
private theorem p94_393_pass96 : Beyond 96 := beyond (b:=211) (by decide) (appendRange (appendRange p94_393_line96_194 p94_393_line96_200) p94_393_line96_206)

private theorem p94_393_line97_194 : Range (Check 97 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_393_line97_200 : Range (Check 97 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_393_line97_206 : Range (Check 97 5450) 206 212 := fromFin (by decide +kernel)
private theorem p94_393_pass97 : Beyond 97 := beyond (b:=212) (by decide) (appendRange (appendRange p94_393_line97_194 p94_393_line97_200) p94_393_line97_206)

private theorem p94_393_line98_194 : Range (Check 98 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_393_line98_200 : Range (Check 98 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_393_line98_206 : Range (Check 98 5450) 206 212 := fromFin (by decide +kernel)
private theorem p94_393_pass98 : Beyond 98 := beyond (b:=212) (by decide) (appendRange (appendRange p94_393_line98_194 p94_393_line98_200) p94_393_line98_206)

private theorem p94_393_line99_194 : Range (Check 99 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_393_line99_200 : Range (Check 99 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_393_line99_206 : Range (Check 99 5450) 206 212 := fromFin (by decide +kernel)
private theorem p94_393_pass99 : Beyond 99 := beyond (b:=212) (by decide) (appendRange (appendRange p94_393_line99_194 p94_393_line99_200) p94_393_line99_206)

theorem partBeyond93 : Range Beyond 93 100 := by
  intro s hs hu
  by_cases h93 : s=93
  · subst s; exact p94_393_pass93
  by_cases h94 : s=94
  · subst s; exact p94_393_pass94
  by_cases h95 : s=95
  · subst s; exact p94_393_pass95
  by_cases h96 : s=96
  · subst s; exact p94_393_pass96
  by_cases h97 : s=97
  · subst s; exact p94_393_pass97
  by_cases h98 : s=98
  · subst s; exact p94_393_pass98
  have h : s=99 := by omega
  subst s; exact p94_393_pass99

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighBeyond100 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem p94_394_line100_194 : Range (Check 100 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_394_line100_200 : Range (Check 100 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_394_line100_206 : Range (Check 100 5450) 206 212 := fromFin (by decide +kernel)
private theorem p94_394_line100_212 : Range (Check 100 5450) 212 213 := fromFin (by decide +kernel)
private theorem p94_394_pass100 : Beyond 100 := beyond (b:=213) (by decide) (appendRange (appendRange (appendRange p94_394_line100_194 p94_394_line100_200) p94_394_line100_206) p94_394_line100_212)

private theorem p94_394_line101_194 : Range (Check 101 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_394_line101_200 : Range (Check 101 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_394_line101_206 : Range (Check 101 5450) 206 212 := fromFin (by decide +kernel)
private theorem p94_394_line101_212 : Range (Check 101 5450) 212 213 := fromFin (by decide +kernel)
private theorem p94_394_pass101 : Beyond 101 := beyond (b:=213) (by decide) (appendRange (appendRange (appendRange p94_394_line101_194 p94_394_line101_200) p94_394_line101_206) p94_394_line101_212)

private theorem p94_394_line102_194 : Range (Check 102 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_394_line102_200 : Range (Check 102 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_394_line102_206 : Range (Check 102 5450) 206 212 := fromFin (by decide +kernel)
private theorem p94_394_line102_212 : Range (Check 102 5450) 212 214 := fromFin (by decide +kernel)
private theorem p94_394_pass102 : Beyond 102 := beyond (b:=214) (by decide) (appendRange (appendRange (appendRange p94_394_line102_194 p94_394_line102_200) p94_394_line102_206) p94_394_line102_212)

private theorem p94_394_line103_194 : Range (Check 103 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_394_line103_200 : Range (Check 103 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_394_line103_206 : Range (Check 103 5450) 206 212 := fromFin (by decide +kernel)
private theorem p94_394_line103_212 : Range (Check 103 5450) 212 214 := fromFin (by decide +kernel)
private theorem p94_394_pass103 : Beyond 103 := beyond (b:=214) (by decide) (appendRange (appendRange (appendRange p94_394_line103_194 p94_394_line103_200) p94_394_line103_206) p94_394_line103_212)

private theorem p94_394_line104_194 : Range (Check 104 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_394_line104_200 : Range (Check 104 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_394_line104_206 : Range (Check 104 5450) 206 212 := fromFin (by decide +kernel)
private theorem p94_394_line104_212 : Range (Check 104 5450) 212 215 := fromFin (by decide +kernel)
private theorem p94_394_pass104 : Beyond 104 := beyond (b:=215) (by decide) (appendRange (appendRange (appendRange p94_394_line104_194 p94_394_line104_200) p94_394_line104_206) p94_394_line104_212)

private theorem p94_394_line105_194 : Range (Check 105 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_394_line105_200 : Range (Check 105 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_394_line105_206 : Range (Check 105 5450) 206 212 := fromFin (by decide +kernel)
private theorem p94_394_line105_212 : Range (Check 105 5450) 212 215 := fromFin (by decide +kernel)
private theorem p94_394_pass105 : Beyond 105 := beyond (b:=215) (by decide) (appendRange (appendRange (appendRange p94_394_line105_194 p94_394_line105_200) p94_394_line105_206) p94_394_line105_212)

theorem partBeyond100 : Range Beyond 100 106 := by
  intro s hs hu
  by_cases h100 : s=100
  · subst s; exact p94_394_pass100
  by_cases h101 : s=101
  · subst s; exact p94_394_pass101
  by_cases h102 : s=102
  · subst s; exact p94_394_pass102
  by_cases h103 : s=103
  · subst s; exact p94_394_pass103
  by_cases h104 : s=104
  · subst s; exact p94_394_pass104
  have h : s=105 := by omega
  subst s; exact p94_394_pass105

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighBeyond106 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem p94_395_line106_194 : Range (Check 106 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_395_line106_200 : Range (Check 106 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_395_line106_206 : Range (Check 106 5450) 206 212 := fromFin (by decide +kernel)
private theorem p94_395_line106_212 : Range (Check 106 5450) 212 216 := fromFin (by decide +kernel)
private theorem p94_395_pass106 : Beyond 106 := beyond (b:=216) (by decide) (appendRange (appendRange (appendRange p94_395_line106_194 p94_395_line106_200) p94_395_line106_206) p94_395_line106_212)

private theorem p94_395_line107_194 : Range (Check 107 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_395_line107_200 : Range (Check 107 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_395_line107_206 : Range (Check 107 5450) 206 212 := fromFin (by decide +kernel)
private theorem p94_395_line107_212 : Range (Check 107 5450) 212 216 := fromFin (by decide +kernel)
private theorem p94_395_pass107 : Beyond 107 := beyond (b:=216) (by decide) (appendRange (appendRange (appendRange p94_395_line107_194 p94_395_line107_200) p94_395_line107_206) p94_395_line107_212)

private theorem p94_395_line108_194 : Range (Check 108 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_395_line108_200 : Range (Check 108 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_395_line108_206 : Range (Check 108 5450) 206 212 := fromFin (by decide +kernel)
private theorem p94_395_line108_212 : Range (Check 108 5450) 212 217 := fromFin (by decide +kernel)
private theorem p94_395_pass108 : Beyond 108 := beyond (b:=217) (by decide) (appendRange (appendRange (appendRange p94_395_line108_194 p94_395_line108_200) p94_395_line108_206) p94_395_line108_212)

private theorem p94_395_line109_194 : Range (Check 109 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_395_line109_200 : Range (Check 109 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_395_line109_206 : Range (Check 109 5450) 206 212 := fromFin (by decide +kernel)
private theorem p94_395_line109_212 : Range (Check 109 5450) 212 217 := fromFin (by decide +kernel)
private theorem p94_395_pass109 : Beyond 109 := beyond (b:=217) (by decide) (appendRange (appendRange (appendRange p94_395_line109_194 p94_395_line109_200) p94_395_line109_206) p94_395_line109_212)

private theorem p94_395_line110_194 : Range (Check 110 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_395_line110_200 : Range (Check 110 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_395_line110_206 : Range (Check 110 5450) 206 212 := fromFin (by decide +kernel)
private theorem p94_395_line110_212 : Range (Check 110 5450) 212 218 := fromFin (by decide +kernel)
private theorem p94_395_pass110 : Beyond 110 := beyond (b:=218) (by decide) (appendRange (appendRange (appendRange p94_395_line110_194 p94_395_line110_200) p94_395_line110_206) p94_395_line110_212)

private theorem p94_395_line111_194 : Range (Check 111 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_395_line111_200 : Range (Check 111 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_395_line111_206 : Range (Check 111 5450) 206 212 := fromFin (by decide +kernel)
private theorem p94_395_line111_212 : Range (Check 111 5450) 212 218 := fromFin (by decide +kernel)
private theorem p94_395_pass111 : Beyond 111 := beyond (b:=218) (by decide) (appendRange (appendRange (appendRange p94_395_line111_194 p94_395_line111_200) p94_395_line111_206) p94_395_line111_212)

theorem partBeyond106 : Range Beyond 106 112 := by
  intro s hs hu
  by_cases h106 : s=106
  · subst s; exact p94_395_pass106
  by_cases h107 : s=107
  · subst s; exact p94_395_pass107
  by_cases h108 : s=108
  · subst s; exact p94_395_pass108
  by_cases h109 : s=109
  · subst s; exact p94_395_pass109
  by_cases h110 : s=110
  · subst s; exact p94_395_pass110
  have h : s=111 := by omega
  subst s; exact p94_395_pass111

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighBeyond112 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem p94_396_line112_194 : Range (Check 112 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_396_line112_200 : Range (Check 112 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_396_line112_206 : Range (Check 112 5450) 206 212 := fromFin (by decide +kernel)
private theorem p94_396_line112_212 : Range (Check 112 5450) 212 218 := fromFin (by decide +kernel)
private theorem p94_396_pass112 : Beyond 112 := beyond (b:=218) (by decide) (appendRange (appendRange (appendRange p94_396_line112_194 p94_396_line112_200) p94_396_line112_206) p94_396_line112_212)

private theorem p94_396_line113_194 : Range (Check 113 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_396_line113_200 : Range (Check 113 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_396_line113_206 : Range (Check 113 5450) 206 212 := fromFin (by decide +kernel)
private theorem p94_396_line113_212 : Range (Check 113 5450) 212 218 := fromFin (by decide +kernel)
private theorem p94_396_line113_218 : Range (Check 113 5450) 218 219 := fromFin (by decide +kernel)
private theorem p94_396_pass113 : Beyond 113 := beyond (b:=219) (by decide) (appendRange (appendRange (appendRange (appendRange p94_396_line113_194 p94_396_line113_200) p94_396_line113_206) p94_396_line113_212) p94_396_line113_218)

private theorem p94_396_line114_194 : Range (Check 114 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_396_line114_200 : Range (Check 114 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_396_line114_206 : Range (Check 114 5450) 206 212 := fromFin (by decide +kernel)
private theorem p94_396_line114_212 : Range (Check 114 5450) 212 218 := fromFin (by decide +kernel)
private theorem p94_396_line114_218 : Range (Check 114 5450) 218 219 := fromFin (by decide +kernel)
private theorem p94_396_pass114 : Beyond 114 := beyond (b:=219) (by decide) (appendRange (appendRange (appendRange (appendRange p94_396_line114_194 p94_396_line114_200) p94_396_line114_206) p94_396_line114_212) p94_396_line114_218)

private theorem p94_396_line115_194 : Range (Check 115 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_396_line115_200 : Range (Check 115 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_396_line115_206 : Range (Check 115 5450) 206 212 := fromFin (by decide +kernel)
private theorem p94_396_line115_212 : Range (Check 115 5450) 212 218 := fromFin (by decide +kernel)
private theorem p94_396_line115_218 : Range (Check 115 5450) 218 220 := fromFin (by decide +kernel)
private theorem p94_396_pass115 : Beyond 115 := beyond (b:=220) (by decide) (appendRange (appendRange (appendRange (appendRange p94_396_line115_194 p94_396_line115_200) p94_396_line115_206) p94_396_line115_212) p94_396_line115_218)

private theorem p94_396_line116_194 : Range (Check 116 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_396_line116_200 : Range (Check 116 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_396_line116_206 : Range (Check 116 5450) 206 212 := fromFin (by decide +kernel)
private theorem p94_396_line116_212 : Range (Check 116 5450) 212 218 := fromFin (by decide +kernel)
private theorem p94_396_line116_218 : Range (Check 116 5450) 218 220 := fromFin (by decide +kernel)
private theorem p94_396_pass116 : Beyond 116 := beyond (b:=220) (by decide) (appendRange (appendRange (appendRange (appendRange p94_396_line116_194 p94_396_line116_200) p94_396_line116_206) p94_396_line116_212) p94_396_line116_218)

theorem partBeyond112 : Range Beyond 112 117 := by
  intro s hs hu
  by_cases h112 : s=112
  · subst s; exact p94_396_pass112
  by_cases h113 : s=113
  · subst s; exact p94_396_pass113
  by_cases h114 : s=114
  · subst s; exact p94_396_pass114
  by_cases h115 : s=115
  · subst s; exact p94_396_pass115
  have h : s=116 := by omega
  subst s; exact p94_396_pass116

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end
