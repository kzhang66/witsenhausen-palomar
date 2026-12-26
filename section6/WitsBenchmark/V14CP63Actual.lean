/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP63Integral
public import WitsBenchmark.V14CP63Bars
public import WitsBenchmark.V14CP63Moment_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Corrected
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 24000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s l h t : ℕ} {a q r u y v : ℝ}

theorem odds_107 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : centerLo 7 ≤ a) (hl : 1.9 ≤ a-r)
    (hw : WeightBand a 1.9 0.125)
    (hq : node 107 ≤ q) (hc : Opt (p.k^2) (R (p.fit T)) (a+q) u)
    (hd : 4.025 ≤ u-a) (hD : u-a ≤ (h:ℝ)/1000) (hH : h ≤ 5158)
    (hK : leftSignal T (a+q)-a ≤ 0.486)
    (hy : 1 ≤ u-a+y) (hy' : y ≤ 0) (hv : 0 ≤ v) (hcap : v ≤ 11.476)
    (hB : v ≤ baseOdds 11.476 ((h:ℝ)/1000+0.084) y) :
    (u-a-(leftSignal T (a+q)-a)/2)*(v/(1+v)) ≤ Trace.F p.source (Iic (a+q)) T u y := by
  have hm : (width 5:ℝ)/40 ≤ 1.9 := by norm_num [width]
  have h₀ : width 5 < origin 7 := by decide
  have h₁ : 11.476 ≤ floorProb p 7 107 1.9 := by
    have h := Numeric.mass (p:=p) (s:=7) (j:=107) hp h₀ hm bounds_107.1
    norm_num [Numeric.trial] at h ⊢
    exact h
  have h₂ : 1.59 ≤ tail p (centerLo 7-1.9)/tail p (centerLo 7+0)-1 := by
    have h := Numeric.mass (p:=p) (s:=7) (j:=0) hp h₀ hm bounds_107.2.1
    norm_num [Numeric.trial,floorProb,node] at h ⊢
    exact h
  have h₃ : 3.795 ≤ floorProb p 7 107 0 := by
    have h := Numeric.mass (p:=p) (s:=7) (j:=107) (w:=0) (m:=0)
      hp (by decide) (by norm_num) bounds_107.2.2
    norm_num [Numeric.trial] at h ⊢
    exact h
  have hS := split_odds (B:=0.084) ht hp hk hi ho hl hw ha hq (by norm_num [node])
    h₁ h₃ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hD hy
  have hδ : 0 ≤ leftSignal T (a+q)-a := by
    simpa [sideValue] using (ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩).2.1
  have h₄ := reserve_mass (p:=p) (A:=centerLo 7) (Q:=node 107) (L:=1.9) h₁ h₂
  have hC := moment_credit (g:=u-a-(leftSignal T (a+q)-a)) ht hp hk hi ho hl hw ha hq
    (by norm_num [node]) h₄ (by norm_num) hD hy hc (by linarith only) (by linarith only) hδ
  have hH' : (h:ℝ) ≤ 5158 := by exact_mod_cast hH
  exact reserve_posterior hv hcap (hB.trans hS) hd hδ hK
    ((mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right hB (by norm_num : (0:ℝ) ≤ 2)).trans
        (reserve_odds (by linarith only [hH']) hy')) hδ).trans hC)

theorem short_107 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : centerLo 7 ≤ a)
    (hb : Bands a (a-r) (centerHi s) ((width 5:ℝ)/40) (span s 5)
      ((5:ℝ)/40) (shift 5) (pad 5))
    (hq : node 107 ≤ q) (hc : Candidate T (R (p.fit T)) a q u)
    (hd : 4.025 ≤ u-a) (hv : 0.27 ≤ R (p.fit T) u)
    (hK : leftSignal T (a+q)-a ≤ ((486:ℕ):ℝ)/1000)
    (hQ : q ≤ ((2700:ℕ):ℝ)/1000) (hC : R (p.fit T) a < ((220:ℕ):ℝ)/1000) : False := by
  have hk' : p.k^2=0.04 := by rw [hk];norm_num
  have hopt : Opt (p.k^2) (R (p.fit T)) (a+q) u := by rw [hk'];exact hc.chosen
  have hU := size_limit (D:=5158) hc hv (by linarith only [ho.lower]) hQ hC (by decide) (by decide)
  obtain ⟨l,h,t,hx,hw⟩ := cover strip_107
    (by norm_num;linarith only [hd] : ((4025:ℕ):ℝ)/1000 ≤ u-a) hU
  have he : WeightBand a 1.9 0.125 := by
    rw [show (1.9:ℝ)=(width 5:ℝ)/40 by norm_num [width],show (0.125:ℝ)=5/40 by norm_num]
    exact hb.weight
  have hK' : leftSignal T (a+q)-a ≤ 0.486 := by linarith only [hK]
  have hH : h ≤ 5158 := hx.2.1
  have hP : (u-a-(leftSignal T (a+q)-a)/2)^2 * val (tally 11476 (h+84) l) ≤ R (p.fit T) u := by
    refine Fine.Corrected.posterior_sum ht hopt (by linarith only [hK',hd]) hx.1
      (by linarith only [hK',hw.1]) (by decide) ?_
    intro x hx' v hv' hcap hB
    apply odds_107 ht hp hk' hi ho ha (min_incoming hi) he hq hopt hd hw.2 hH hK'
      (by linarith only [hx'.1,hw.1]) hx'.2.le hv'
    · norm_num [Numeric.trial] at hcap ⊢
      exact hcap
    · rw [show ((h+84:ℕ):ℝ)/1000 = (h:ℝ)/1000+0.084 by push_cast;ring] at hB
      norm_num [Numeric.trial] at hB ⊢
      exact hB
  have hg := paid (δ:=(leftSignal T (a+q)-a)/2) (r:=u-(a+q)) hx hP
    (by linarith only [hK']) (by linarith only [hw.1]) (by linarith only [hw.1])
    (by linarith only [ho.lower]) hQ hv
  linarith only [hg,trace_square ho hc.chosen,hC,sq_nonneg (leftSignal T (a+q)-a)]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Corrected
