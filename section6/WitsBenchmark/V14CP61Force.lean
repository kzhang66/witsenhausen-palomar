/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP61Drop
public import WitsBenchmark.V14CP61Credit

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 24000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b l h z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

theorem subset_edge (hl : K+3132 ≤ l) (hk : 468 ≤ K) :
    Ioc (edge (80+count (l-K+468))) (edge 80) ⊆ Ico (1-(l:ℝ)/1000) 0 := by
  intro y hy
  have h : 10*(80+count (l-K+468))+1000 ≤ l := by unfold count; omega
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at h'
  obtain ⟨h₀,h₁⟩ := hy
  unfold edge at h₀ h₁
  push_cast at h₀ h₁
  constructor <;> linarith only [h₀,h₁,h']

theorem full_pressure (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : centerLo A ≤ a) (hb : Bands a (a-r) (centerHi s) m M β ξ c)
    (hq : node J ≤ q) (hc : Candidate T (R (p.fit T)) a q u)
    (hl : K+3132 ≤ l) (hK : 468 ≤ K)
    (hd : u-a ∈ Icc ((l:ℝ)/1000) ((h:ℝ)/1000))
    (hM : Numeric.trial z ≤ floorProb p A J m) (hz : 0 < z) (hw : β=(b:ℝ)/40)
    (hj : leftSignal T (a+q)-a ≤ (K:ℝ)/1000) :
    (u-leftSignal T (a+q))^2 * val (tally z (h+25*b) (l-K+468)) ≤ R (p.fit T) u := by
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
  have hbar := (pressure_bounds (E':=∅) ht hp hk' hi ho hb.range.1 hb.weight ha hq
    (by unfold node; positivity) hM (Numeric.positive hz) hd.2 hd.1 hc.chosen (hg.trans_le he) le_rfl
    measurableSet_Ioc MeasurableSet.empty (subset_edge hl hK) (empty_subset _) (by norm_num : (0:ℝ)<1)).1
  have heq : (h:ℝ)/1000+β=((h+25*b:ℕ):ℝ)/1000 := by push_cast;linarith only [hw]
  rw [heq] at hbar
  have hh := risk_sum (D:=((h+25*b:ℕ):ℝ)/1000) (Numeric.positive hz) (by positivity)
    hg he (count (l-K+468))
  exact (mul_le_mul_of_nonneg_left (price61 hn hz) (sq_nonneg _)).trans (hh.trans hbar)

theorem reject (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : centerLo A ≤ a) (hb : Bands a (a-r) (centerHi s) m M β ξ c)
    (hq : node J ≤ q) (hc : Candidate T (R (p.fit T)) a q u)
    (hK : 468 ≤ K) (hd : u-a ∈ Icc ((l:ℝ)/1000) ((h:ℝ)/1000))
    (hM : Numeric.trial z ≤ floorProb p A J m) (hz : 0 < z) (hw : β=(b:ℝ)/40)
    (hj : leftSignal T (a+q)-a ≤ (K:ℝ)/1000)
    (hQ : q ≤ (Q:ℝ)/1000) (hC : R (p.fit T) a < (C:ℝ)/1000)
    (hx : Test b z Q K C l h) : False := by
  have hP := full_pressure ht hp hk hi ho ha hb hq hc hx.1 hK hd hM hz hw hj
  have hg := cash_out (D:=u-(a+q)) hx hP hj (by linarith only [hd.1])
    (by linarith only [hd.1]) (by linarith only [ho.lower]) hQ
  linarith only [hg,trace_square ho hc.chosen,hC]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit
