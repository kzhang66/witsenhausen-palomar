/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP62Double
public import WitsBenchmark.V14CP62Bound

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 24000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b l h z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

variable {B w t D : ℕ}

theorem mix_beta (hw : w ≤ z) (hc : (z-w)*25*b ≤ z*B) (hb : β=(b:ℝ)/40) :
    Numeric.trial w ≤ Numeric.trial z ∧
    (Numeric.trial z-Numeric.trial w)*β ≤ Numeric.trial z*((B:ℝ)/1000) := by
  have h₀ := Nat.cast_le (α:=ℝ) |>.mpr hw
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr hc
  push_cast [Nat.cast_sub hw] at h₁
  rw [hb]
  unfold Numeric.trial
  constructor <;> linarith only [h₀,h₁]

theorem mixed_pressure (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : centerLo A ≤ a) (hb : Bands a (a-r) (centerHi s) m M β ξ c)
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
    (fun _ hy => split_odds ht hp hk' hi ho hb.range.1 hb.weight ha hq
      (by unfold node; positivity) hM hW (by positivity) (by unfold Numeric.trial;positivity)
      hw hβ hd.2 (by linarith only [hd.1,(h₁ hy).1]))
  rw [show (h:ℝ)/1000+(B:ℝ)/1000=((h+B:ℕ):ℝ)/1000 by push_cast;ring] at hbar
  have hh := risk_sum (D:=((h+B:ℕ):ℝ)/1000) (Numeric.positive hz) (by positivity)
    hg he (count (l-K+468))
  exact (mul_le_mul_of_nonneg_left (price61 hn hz) (sq_nonneg _)).trans (hh.trans hbar)


theorem payment (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : centerLo A ≤ a) (hb : Bands a (a-r) (centerHi s) m M β ξ c)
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
  have hP := mixed_pressure ht hp hk hi ho ha hb hq hc hx.1 hK hd hM hz hN hw₁ hw₂ hj
  have hg := paid (r:=u-(a+q)) hx hP hj (by linarith only [hd.1])
    (by linarith only [hd.1]) (by linarith only [ho.lower]) hQ hv
  linarith only [hg,trace_square ho hc.chosen,hC]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted
