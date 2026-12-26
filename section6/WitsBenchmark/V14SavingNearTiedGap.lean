/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingNearTied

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

namespace Near
open TableBound
variable {q L θ' ζ c M : ℝ}

variable {i j K : ℕ}

theorem gap_valid (hb : TieBox i j K q D V) (_hq : 1.2 < q)
    (hu : u-a=D+q) (hg : u-a-rate q*q ≤ u-leftSignal T (a+q)) :
    gapFloor i j ≤ u-leftSignal T (a+q) ∧
    u-a ∈ Ico (node i) (node i+0.05) ∧ 0 < gapFloor i j := by
  have hq' := hb.qCell
  have hd := hb.dCell
  unfold floorD at hd
  have hd' : u-a ∈ Ico (node i) (node i+0.05) := by
    constructor <;> linarith only [hu,hq'.1,hq'.2,hd.1,hd.2]
  have hh : rate q*q ≤ slopeEdge j*(node j+0.025) := by
    unfold slopeEdge rate
    have hh := hq'.2
    split_ifs <;> linarith
  have hn : 101 ≤ (i:ℝ) := by exact_mod_cast hb.signal.1
  have hj : (j:ℝ) ≤ 229 := by exact_mod_cast hb.offset.2
  unfold gapFloor
  refine ⟨by linarith only [hg,hh,hd'.1],hd',?_⟩
  unfold slopeEdge rate node
  split <;> linarith only [hn,hj]

theorem every_candidate (h : Candidate T (R f) a q u) (hr : R f a < 0.22)
    (hq : 1.2 < q) (hu : q < goal a (R f a)) :
    ∃ i j k, TieBox i j k q (u-(a+q)) (R f u) ∧
      gapFloor i j ≤ u-leftSignal T (a+q) ∧
      u-a ∈ Ico (node i) (node i+0.05) ∧ 0 < gapFloor i j := by
  obtain ⟨_,hd,hv⟩ := signed_bounds h hr hq hu
  have he : u-a=u-(a+q)+q := by ring
  obtain ⟨i,j,k,hb⟩ := cover_signed ⟨hq,hu.trans_le (goal_bounds _ _).2⟩
    (D:=u-(a+q)) (by rw [←he]; exact ⟨h.spread,hd⟩) ⟨R_nn f u,hv⟩
  exact ⟨i,j,k,hb,gap_valid hb hq he h.gap⟩

def TestOne (i j K : ℕ) :=
  4.2 < gapFloor i j ∧ 2.30 < node j ∧ 1.9 ≤ floorD i j ∧
  floorD i j < 5.85 ∧ floorV K < 0.27

theorem passes (hb : TieBox i j K q (u-(a+q)) (f u))
    (hg : gapFloor i j ≤ u-leftSignal T (a+q)) (ht : TestOne i j K) :
    4.2 < u-leftSignal T (a+q) ∧ 2.30 < q ∧ u-(a+q) ∈ Ico (1.9:ℝ) 5.85 ∧ f u < 0.27 := by
  obtain ⟨ha,hl,hm,hn,hk⟩ := ht
  have hD : floorD i j + 0.025 ≤ 5.85 := by
    unfold floorD node at hn ⊢
    have he : i < j+234 := by
      exact_mod_cast (show (i:ℝ) < (j:ℝ)+234 by linarith only [hn])
    have hh : (i:ℝ) ≤ (j:ℝ)+233 := by exact_mod_cast (show i ≤ j+233 by omega)
    linarith only [hh]
  have hV : floorV K + 0.01 ≤ 0.27 := by
    unfold floorV at hk ⊢
    have he : K < 27 := by exact_mod_cast (show (K:ℝ)<27 by linarith only [hk])
    have hh : (K:ℝ) ≤ 26 := by exact_mod_cast (show K ≤ 26 by omega)
    linarith only [hh]
  exact ⟨ha.trans_le hg,hl.trans_le hb.qCell.1,
    ⟨hm.trans hb.dCell.1,hb.dCell.2.trans_le hD⟩,hb.vCell.2.trans_le hV⟩

end Near
end Wits.Gaussian.V14.Saving
