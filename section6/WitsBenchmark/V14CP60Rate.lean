/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP60Rect

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A b l h z : ℕ} {a q r u m M β ξ c : ℝ}

/-- The range of integration fits inside the physical observation interval. -/
theorem inside (hl : 4025 ≤ l) :
    Ioc (edge (80+count l)) (edge 80) ⊆ Ico (1-(l:ℝ)/1000) 0 := by
  intro y hy
  have h : 10*(80+count l)+1000 ≤ l := by unfold count; omega
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at h'
  obtain ⟨h₀,h₁⟩ := hy
  unfold edge at h₀ h₁
  push_cast at h₀ h₁
  constructor <;> linarith only [h₀,h₁,h']

theorem fine_pressure (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : centerLo A ≤ a) (hb : Bands a (a-r) (centerHi s) m M β ξ c)
    (hq : q ∈ Ico (2.575:ℝ) 2.60) (hc : Candidate T (R (p.fit T)) a q u)
    (hl : 4025 ≤ l) (hd : u-a ∈ Icc ((l:ℝ)/1000) ((h:ℝ)/1000))
    (hM : Numeric.trial z ≤ floorProb p A 103 m) (hz : 0 < z) (hw : β=(b:ℝ)/40) :
    (((l:ℝ)-468)/1000)^2 * val (tally z (h+25*b) l) ≤ R (p.fit T) u := by
  have hk' : p.k^2=0.04 := by rw [hk];norm_num
  have h₀ : (4025:ℝ) ≤ l := by exact_mod_cast hl
  have hg : 0 < ((l:ℝ)-468)/1000 := by linarith only [h₀]
  have hj : ((l:ℝ)-468)/1000 ≤ u-leftSignal T (a+q) := by
    have hv := hc.gap
    rw [Saving.Near.rate,if_pos (by linarith only [hq.2] : q ≤ 3)] at hv
    linarith only [hv,hq.2,hd.1]
  have hq' : node 103 ≤ q := by norm_num [node];linarith only [hq.1]
  have hbar := (pressure_bounds (E':=∅) ht hp hk' hi ho hb.range.1 hb.weight ha hq'
    (by unfold node; positivity) hM (Numeric.positive hz) hd.2 hd.1 hc.chosen hg hj
    measurableSet_Ioc MeasurableSet.empty (inside hl) (empty_subset _) (by norm_num : (0:ℝ)<1)).1
  have he : (h:ℝ)/1000+β=((h+25*b:ℕ):ℝ)/1000 := by push_cast;linarith only [hw]
  rw [he] at hbar
  exact (mul_le_mul_of_nonneg_left (price hl hz) (sq_nonneg _)).trans
    ((risk_sum (D:=((h+25*b:ℕ):ℝ)/1000) (Numeric.positive hz) (by positivity) hg le_rfl (count l)).trans hbar)

theorem fine_reject (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : centerLo A ≤ a) (hb : Bands a (a-r) (centerHi s) m M β ξ c)
    (hq : q ∈ Ico (2.575:ℝ) 2.60) (hc : Candidate T (R (p.fit T)) a q u)
    (hl : 4025 ≤ l) (hd : u-a ∈ Icc ((l:ℝ)/1000) ((h:ℝ)/1000))
    (hM : Numeric.trial z ≤ floorProb p A 103 m) (hz : 0 < z) (hw : β=(b:ℝ)/40)
    (hx : Good b z l h) : False := by
  have H := fine_pressure ht hp hk hi ho ha hb hq hc hl hd hM hz hw
  have h₀ : (4025:ℝ) ≤ l := by exact_mod_cast hl
  have h₁ := pow_le_pow_left₀ (by linarith only [h₀] : 0 ≤ ((l:ℝ)-2600)/1000)
    (by linarith only [hd.1,hq.2] : ((l:ℝ)-2600)/1000 ≤ u-(a+q)) 2
  have h₂ := pow_le_pow_left₀ (by linarith only [hq.1]) hq.2.le 2
  linarith only [price_cast hl hx,H,h₁,h₂,hc.high,hi.risk]

theorem signal_limit (hi : IncomingData T (R (p.fit T)) r a)
    (hq : q ∈ Ico (2.575:ℝ) 2.60) (hc : Candidate T (R (p.fit T)) a q u)
    (hv : 0.27 ≤ R (p.fit T) u) : u-a < 4.95 := by
  by_contra! h
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.35)
    (by linarith only [h,hq.2] : 2.35 ≤ u-(a+q)) 2
  have h₂ := pow_le_pow_left₀ (by linarith only [hq.1]) hq.2.le 2
  linarith only [h₁,h₂,hc.high,hi.risk,hv]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine
