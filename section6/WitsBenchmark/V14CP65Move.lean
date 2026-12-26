/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP65Interval

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Flat
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 24000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {A J Q C z w V : ℕ} {a q r u x v M P N : ℝ}


theorem displacement (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hm : Marked.ThreeBounds (R (p.fit T)) a) (hr : R (p.fit T) u < 0.70)
    (hd : 4.025 ≤ u-a) (hg : 3.5 ≤ u-leftSignal T (a+q))
    (hq : q ∈ Ico (2.675:ℝ) 4.55) : 4.11 < u-a := by
  by_contra! hu
  have h107 : node 107 ≤ q := by norm_num [node];linarith only [hq.1]
  have h182 : q ≤ node 182 := by norm_num [node];linarith only [hq.2]
  rcases le_total a 11.75 with ha|ha
  · have hA : centerLo 0 ≤ a := by norm_num [centerLo];linarith only [hi.first,ha]
    have hC : R (p.fit T) a < ((170:ℕ):ℝ)/1000 := by
      have h : |a| ≤ 11.80 := by
        rw [abs_of_nonneg (by linarith only [hi.first] : (0:ℝ) ≤ a)]
        linarith only [ha]
      linarith only [hm.2.1 h]
    have H {i j z w v : ℕ} (h : Cell 0 i j 170 z w v) :=
      eliminate ht hp hk hi ho hc hA he hC hr hd hu hg h
    rcases le_total q (node 122) with hx|h122
    · exact H row0_107 h107 hx
    rcases le_total q (node 131) with hx|h131
    · exact H row0_122 h122 hx
    rcases le_total q (node 137) with hx|h137
    · exact H row0_131 h131 hx
    rcases le_total q (node 141) with hx|h141
    · exact H row0_137 h137 hx
    rcases le_total q (node 143) with hx|h143
    · exact H row0_141 h141 hx
    rcases le_total q (node 145) with hx|h145
    · exact H row0_143 h143 hx
    exact H row0_145 h145 h182
  · have hA : centerLo 7 ≤ a := by norm_num [centerLo];linarith only [hi.first,ha]
    have hC : R (p.fit T) a < ((220:ℕ):ℝ)/1000 := by
      linarith only [hi.risk]
    have H {i j z w v : ℕ} (h : Cell 7 i j 220 z w v) :=
      eliminate ht hp hk hi ho hc hA he hC hr hd hu hg h
    rcases le_total q (node 128) with hx|h128
    · exact H row7_107 h107 hx
    exact H row7_128 h128 h182
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Flat
