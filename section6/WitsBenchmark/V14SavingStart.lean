/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingEnergy
public import WitsBenchmark.V14PacketResult

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

open Geo PacketEstimate

theorem first_input (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hj : Junction (R (p.fit T)) x a l)
    (he : Exterior (R (p.fit T)) T a b r)
    (hr : Regular (R (p.fit T)) a l r) (hs : PacketEstimate.Separated (R (p.fit T)) x a l) :
    a-l ∈ Ioo (2.7:ℝ) 4 ∧
    0.03832*(r-a)^2 ≤ R (p.fit T) (T r)+0.04*(T r-r)^2 ∧
    R (p.fit T) (T r)+0.04*(T r-r)^2 ≤ 0.16+0.04*(r-a)^2 ∧
    T r-leftSignal T r > T r-a-0.175 ∧ b-T r < reach ∧
    0.35-Real.sqrt ((0.35-R (p.fit T) (T r))^2+(0.08*(T r-r)/freq)^2) ≤ R (p.fit T) b ∧
    (0.35-R (p.fit T) (T r))*freq*sin (freq*(b-T r)) ≤
      0.08*(T r-r)*cos (freq*(b-T r)) := by
  have ho := (Remote.canonical_policy ht).opt r
  rw [hk] at ho
  have hy : l ≤ a := hj.cut.2
  have hz : a ≤ r := by linarith only [he.distance.1]
  have hc : ∀ z ∈ Icc a r, CapData (R (p.fit T)) a z := by
    intro z h
    have h₁ := hr z ⟨hy.trans h.1,h.2⟩
    exact ⟨he.outgoing z h,h₁.2.1,h₁.2.2.1⟩
  obtain ⟨h₁,h₂⟩ := first_cost ht he.incoming.next.1 hj.close.2.1.le hz hc ho
  have h₃ := (abs_lt.mp (hr r ⟨hy.trans hz,le_rfl⟩).2.1).2
  rw [he.left] at h₃
  exact ⟨⟨hs.2.2,hj.right.2⟩,h₁,h₂,by linarith only [h₃],
    switch_energy (actual ht) ho he.incoming.next.2.1 he.incoming.member
      (sub_pos.mp he.incoming.length.1)⟩

theorem distance_cap (hV : 0 ≤ V) (h : V+0.04*D^2 ≤ 0.16+0.04*s^2) :
    D^2 ≤ s^2+4 := by linarith

theorem grid_extent (hD : 0 ≤ D) (h₁ : 0 < s) (h₂ : s ≤ 4.15) (hc : D^2 ≤ s^2+4) :
    D < 5 := by nlinarith

theorem opening (hs : 2.45 < s) (hd : 5.25 < s+D) (hd' : s+D < 8.15)
    (hv : V < 0.24) (hl : 0.03832*s^2 ≤ V+0.04*D^2) (hD : 0 < D)
    (hc : D^2 ≤ s^2+4) :
    1.9 < D ∧ D < (8.15^2+4)/(2*8.15) ∧ (8.15^2+4)/(2*8.15) < (4.33:ℝ) := by
  refine ⟨?_,?_,by norm_num⟩
  · by_contra! h
    have hh : 3.35 < s := by linarith
    nlinarith
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2*8.15)]
  nlinarith only [hc,mul_pos (show 0 < 8.15-D-s by linarith) (show 0 < 8.15-D+s by linarith)]

def EntryTests (a q D V : ℝ) : Prop :=
  5.25 < q+D ∧ 2.45 < q ∧ V < 0.24 ∧ (12.92 ≤ a+(q+D)+0.103*D → V < 0.22)

theorem entry_shape (ha : 4 < a) (hd : 0 < u-r) (he : u-a < 8.15)
    (hl : 0.03832*(r-a)^2 ≤ V+0.04*(u-r)^2) (hu : V+0.04*(u-r)^2 ≤ 0.16+0.04*(r-a)^2)
    (hv : 0 ≤ V) (hj : u-a-0.175 < u-l) (ht : EntryTests a (r-a) (u-r) V) :
    6.45 < r ∧ 5.075 < u-l ∧ 1.9 < u-r ∧ u-r < 4.33 := by
  obtain ⟨hd',hq,hv',_⟩ := ht
  obtain ⟨h₁,h₂,h₃⟩ := opening hq hd' (by linarith) hv' hl hd (distance_cap hv hu)
  exact ⟨by linarith,by linarith,h₁,h₂.trans h₃⟩

end Wits.Gaussian.V14.Saving
