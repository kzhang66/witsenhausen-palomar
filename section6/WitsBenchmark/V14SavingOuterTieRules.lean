/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingNearTiedGap

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving.Near
variable {i j k s : ℕ} {L : ℝ}

def TestTwo (s i j k : ℕ) :=
  let x := centerLo s + node j
  let D := floorD i j
  floorV k < 0.22 ∧ floorV k < 0.24 ∧ (D < 2.5 → x+D+0.81 < 25) ∧
    1.08*(D+0.025) < maxLength (x+D)

theorem second_pass (ha : a ∈ Icc (centerLo s) (centerHi s))
    (hc : TieBox i j k q (T (a+q)-(a+q)) (f (T (a+q))))
    (he : TestTwo s i j k) : LastPass T f (a+q) := by
  obtain ⟨hv,_,hl,hu⟩ := he
  have hk : k<22 := by
    unfold floorV at hv
    exact_mod_cast (show (k:ℝ) < 22 by linarith only [hv])
  have ht : floorV k+0.01 ≤ 0.22 := by
    have hh : (k:ℝ) ≤ 21 := by exact_mod_cast (show k ≤ 21 by omega)
    unfold floorV;linarith only [hh]
  refine ⟨hc.vCell.2.trans_le ht,centerLo s+node j,floorD i j,add_le_add ha.1 hc.qCell.1,
    ?_,hc.dCell.1,hc.dCell.2.le,hl,hu⟩
  have hh := ha.2
  rw [centerHi] at hh
  linarith only [hh,hc.qCell.2]

theorem candidate_reach (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (hu : L ≤ goal a (R (p.fit T) a))
    (hr : NearConclusion (R (p.fit T)) a L) (hd : FirstDeparture (R (p.fit T)) a L q) :
    Reach T (R (p.fit T)) a q := by
  have hh := (departure_signals ht hk hd).2.2.1
  exact keep ht hk hi.center hi.risk.le hr (by linarith only [hd.1.1]) (hu.trans (goal_bounds _ _).2)
    hd.1.2 hd.2.2.1 hh

theorem actual_candidate (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a)
    (hr : NearConclusion (R (p.fit T)) a L)
    (hd : FirstDeparture (R (p.fit T)) a L q) :
    Candidate T (R (p.fit T)) a q (T (a+q)) := by
  obtain ⟨_,ho,_,_,h⟩ := departure_signals ht hk hd
  exact outercell ht hk hi.center hi.risk.le hr hd ho (by linarith)


end Wits.Gaussian.V14.Geo.OuterTrial
