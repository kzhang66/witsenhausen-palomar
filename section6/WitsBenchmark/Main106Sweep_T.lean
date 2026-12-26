/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.Main96Gate_T
public import WitsBenchmark.Main96Chain_M
public import WitsBenchmark.Main106Physical_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
set_option maxRecDepth 50000
set_option maxHeartbeats 7000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b r : ℝ}

theorem first_length106 (h : Passage classical T)
    (u : Anchor95 T (R (classical.fit T)) a b r) : 2.45 < r-a := by
  obtain ⟨x,i,j,l,s,hx,hj,e,_,_,hen,_⟩ := h
  obtain ⟨h₁,_,h₂⟩ := anchor95_unique u (anchor95_of_junction hx hj e)
  rw [h₁,h₂]
  exact hen.1.1

/-- Only the first outgoing distance is used for the central gap. -/
theorem sharp_cells106
    (exit : ∀ T ∈ classical.canonical, ∀ {i j r}, Anchor95 T (R (classical.fit T)) i j r → 2.45 < r-i) :
    Actual (fun y => ∀ d : Mark, d.tracks y → d.row < 516 → 866 ≤ d.gap ∧ d.gap ≤ 1682) := by
  intro T ht a p q hw ha hp hq hn hm d hd hi
  have hc : (5*(d.row:ℝ)+d.sub)/400 ≤ p ∧ p ≤ (5*(d.row:ℝ)+d.sub+1)/400 := hd.2.1
  have cap : 5*(d.row:ℝ)+d.sub+1 ≤ 2580 := by
    have hs := hd.1.2.1
    exact_mod_cast (show 5*d.row+d.sub+1 ≤ 2580 by omega)
  obtain ⟨l,a₀,b₀,r,w,_,_⟩ := cover645_105 ht (exit T ht)
    (show p ∈ Icc (0:ℝ) 6.45 from ⟨hw.1,by linarith only [hc.2,cap]⟩)
    ((Wits.Gaussian.V14.Staircase.irremovable_iff (S:=T) ht Filter.EventuallyEq.rfl).mpr hp)
  obtain ⟨_,_,m⟩ := identify105 ht ha hq hn hm w
  apply gap_keys106 (p:=p) (i:=d.row) (m:=d.sub) m.gap
  exact ⟨by rw [abs_of_nonneg hw.1];exact hc,hd.2.2⟩

def reduced106 (d : Mark) := rows106 516 d.row d.sub d.gap

theorem covered106 (hpast : ∀ V ∈ classical.canonical, Passage classical V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    Actual (fun y => ∃ d : Mark, d.tracks y ∧ reduced106 d) := by
  have first := sharp_cells106 (fun V hv _ _ _ => first_length106 (hpast V hv))
  intro T ht a p q hw ha hp hq hn hm
  obtain ⟨d,hd,u⟩ := covered96 hpast he T ht a p q hw ha hp hq hn hm
  exact ⟨d,hd,u,first T ht a p q hw ha hp hq hn hm d hd⟩



end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
