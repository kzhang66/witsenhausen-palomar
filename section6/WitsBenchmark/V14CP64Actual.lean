/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP63Moment_M
public import WitsBenchmark.V14CP63Integral
public import WitsBenchmark.V14CP64Projection

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
set_option maxHeartbeats 9000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {p : Parameters} {A Q L d D z P U v δ : ℝ}

/-- Isolate a part of the lower odds using only the short prior interval.
Both inputs are normalized tail ratios on the original Gaussian law. -/
theorem extra_mass (h : 11.676 ≤ tail p (A-L)/tail p (A+Q)-1)
    (h' : 1.59 ≤ tail p (A-L)/tail p (A+0)-1) :
    7.7 ≤ tail p (A-L)/tail p (A+Q)-tail p A/tail p (A+Q) := by
  rw [add_zero] at h'
  have h₁ := (le_div_iff₀ (tpos p (A+Q))).mp (le_sub_iff_add_le.mp h)
  have h₂ := (le_div_iff₀ (tpos p A)).mp (le_sub_iff_add_le.mp h')
  rw [←sub_div,le_div_iff₀ (tpos p (A+Q))]
  linarith only [h₁,h₂,tpos p (A+Q)]

theorem extra_odds (hD : D ≤ 5.211) (hz : z ≤ 0) :
    baseOdds 11.676 (D+0.084) z / 2 ≤ baseOdds 7.7 (D+0.125) z := by
  let t := -(D+0.084)*(z+(D+0.084)/2)
  let b := -(D+0.125)*(z+(D+0.125)/2)
  have hh : 0.77 ≤ exp (b-t) := by
    apply le_trans _ (Real.add_one_le_exp _)
    unfold b t
    linarith only [hD,hz]
  have h₀ : 0.77*exp t ≤ exp b := by
    rw [Real.exp_sub] at hh
    exact (le_div_iff₀ (exp_pos _)).mp hh
  change 11.676*exp t / 2 ≤ 7.7*exp b
  linarith only [exp_pos t,h₀]

theorem extra_posterior (hv : 0 ≤ v) (hc : v ≤ 11.676) (hp : v ≤ P)
    (hd : 4.025 ≤ d) (hδ : 0 ≤ δ) (hk : δ ≤ 0.491)
    (h : δ*(v/2) ≤ U-P*(d-δ)) :
    (d-δ/2)*(v/(1+v)) ≤ U/(1+P) := by
  have h₀ : 0 ≤ d-δ-δ*v/2 := by
    linarith only [hd,hk,mul_le_mul_of_nonneg_left hc hδ]
  have hp' := hv.trans hp
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hp) h₀,
    mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1+v)]

end Wits.Gaussian.V14.Geo.OuterTrial

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Projection
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 24000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s l h t : ℕ} {a q r u y v : ℝ}

theorem odds_108 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : centerLo 7 ≤ a) (hl : 1.9 ≤ a-r)
    (hw : WeightBand a 1.9 0.125)
    (hq : node 108 ≤ q) (hc : Opt (p.k^2) (R (p.fit T)) (a+q) u)
    (hd : 4.025 ≤ u-a) (hD : u-a ≤ (h:ℝ)/1000) (hH : h ≤ 5211)
    (hK : leftSignal T (a+q)-a ≤ 0.491)
    (hy : 1 ≤ u-a+y) (hy' : y ≤ 0) (hv : 0 ≤ v) (hcap : v ≤ 11.676)
    (hB : v ≤ baseOdds 11.676 ((h:ℝ)/1000+0.084) y) :
    (u-a-(leftSignal T (a+q)-a)/2)*(v/(1+v)) ≤ Trace.F p.source (Iic (a+q)) T u y := by
  have hm : (width 5:ℝ)/40 ≤ 1.9 := by norm_num [width]
  have h₀ : width 5 < origin 7 := by decide
  have h₁ : 11.676 ≤ floorProb p 7 108 1.9 := by
    have h := Numeric.mass (p:=p) (s:=7) (j:=108) hp h₀ hm bounds_108.1
    norm_num [Numeric.trial] at h ⊢
    exact h
  have h₂ : 1.59 ≤ tail p (centerLo 7-1.9)/tail p (centerLo 7+0)-1 := by
    have h := Numeric.mass (p:=p) (s:=7) (j:=0) hp h₀ hm bounds_108.2.1
    norm_num [Numeric.trial,floorProb,node] at h ⊢
    exact h
  have h₃ : 3.872 ≤ floorProb p 7 108 0 := by
    have h := Numeric.mass (p:=p) (s:=7) (j:=108) (w:=0) (m:=0)
      hp (by decide) (by norm_num) bounds_108.2.2
    norm_num [Numeric.trial] at h ⊢
    exact h
  have hS := split_odds (B:=0.084) ht hp hk hi ho hl hw ha hq (by norm_num [node])
    h₁ h₃ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hD hy
  have hδ : 0 ≤ leftSignal T (a+q)-a := by
    simpa [sideValue] using (ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩).2.1
  have h₄ := extra_mass (p:=p) (A:=centerLo 7) (Q:=node 108) (L:=1.9) h₁ h₂
  have hC := moment_credit (g:=u-a-(leftSignal T (a+q)-a)) ht hp hk hi ho hl hw ha hq
    (by norm_num [node]) h₄ (by norm_num) hD hy hc (by linarith only) (by linarith only) hδ
  have hH' : (h:ℝ) ≤ 5211 := by exact_mod_cast hH
  exact extra_posterior hv hcap (hB.trans hS) hd hδ hK
    ((mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right hB (by norm_num : (0:ℝ) ≤ 2)).trans
        (extra_odds (by linarith only [hH']) hy')) hδ).trans hC)

theorem short_108 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : centerLo 7 ≤ a)
    (hb : Bands a (a-r) (centerHi s) ((width 5:ℝ)/40) (span s 5)
      ((5:ℝ)/40) (shift 5) (pad 5))
    (hq : node 108 ≤ q) (hc : Candidate T (R (p.fit T)) a q u)
    (hd : 4.025 ≤ u-a) (hv : 0.27 ≤ R (p.fit T) u)
    (hK : leftSignal T (a+q)-a ≤ ((491:ℕ):ℝ)/1000)
    (hQ : q ≤ ((2725:ℕ):ℝ)/1000) (hC : R (p.fit T) a < ((220:ℕ):ℝ)/1000) : False := by
  have hk' : p.k^2=0.04 := by rw [hk];norm_num
  have hopt : Opt (p.k^2) (R (p.fit T)) (a+q) u := by rw [hk'];exact hc.chosen
  have hU := size_limit (D:=5211) hc hv (by linarith only [ho.lower]) hQ hC (by decide) (by decide)
  obtain ⟨l,h,hx,hw⟩ := cover strip_108
    (by norm_num;linarith only [hd] : ((4025:ℕ):ℝ)/1000 ≤ u-a) hU
  have he : WeightBand a 1.9 0.125 := by
    rw [show (1.9:ℝ)=(width 5:ℝ)/40 by norm_num [width],show (0.125:ℝ)=5/40 by norm_num]
    exact hb.weight
  have hK' : leftSignal T (a+q)-a ≤ 0.491 := by linarith only [hK]
  have hH : h ≤ 5211 := hx.2.1
  have hP : (u-a-(leftSignal T (a+q)-a)/2)^2 * val (tally 11676 (h+84) l) ≤ R (p.fit T) u := by
    refine Fine.Corrected.posterior_sum ht hopt (by linarith only [hK',hd]) hx.1
      (by linarith only [hK',hw.1]) (by decide) ?_
    intro x hx' v hv' hcap hB
    apply odds_108 ht hp hk' hi ho ha (min_incoming hi) he hq hopt hd hw.2 hH hK'
      (by linarith only [hx'.1,hw.1]) hx'.2.le hv'
    · norm_num [Numeric.trial] at hcap ⊢
      exact hcap
    · rw [show ((h+84:ℕ):ℝ)/1000 = (h:ℝ)/1000+0.084 by push_cast;ring] at hB
      norm_num [Numeric.trial] at hB ⊢
      exact hB
  have hg := pay (δ:=leftSignal T (a+q)-a) (r:=u-(a+q)) hx hP
    (by linarith only [hw.1]) (by linarith only [hw.1])
    (by linarith only [ho.lower]) hQ
  linarith only [hg,trace_square ho hc.chosen,hC]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Projection
