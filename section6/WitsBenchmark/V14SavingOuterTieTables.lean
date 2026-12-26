/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterTiePressure
public import WitsBenchmark.V14SavingOuterTieIntegral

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
variable {i j k s n : ℕ} {β L c ξ M V D N : ℝ}

def debitRows (M β : ℝ) (i n : ℕ) :=
  rectangles 80 n (rateRect M (baseP i β+0.05) (pressGap i β))

def feeRows (M β N : ℝ) (i n : ℕ) :=
  rectangles 0 (80+n) (feeRect M (baseP i β+0.05) N)

theorem tie_tables (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : a ∈ Icc (centerLo s) (centerHi s)) (hb : Bands a (a-r) (centerHi s) m L β ξ c)
    (hq : 1.2 < q) (hc : Candidate T (R (p.fit T)) a q u)
    (hh : TieBox i j k q (u-(a+q)) (R (p.fit T) u))
    (hm : M ≤ floorProb p s j m) (hM : 0 < M)
    (hz : 1.275-baseP i β ≤ edge (80+n)) (hn : 0 < N) :
    gapFloor i j^2*debitRows M β i n ≤ R (p.fit T) u ∧
    gapFloor i j^2*feeRows M β N i n-N*(floorV k+0.01) ≤
      Packet.L p.source (Iic (a+q)) T (p.fit T) := by
  have he : Ioc (edge (80+n)) (edge 80) ⊆ Icc (1.275-baseP i β) (-0.8) :=
    fun _ h => ⟨hz.trans h.1.le,h.2.trans (by norm_num [edge])⟩
  have hf : Ioc (edge (0+(80+n))) (edge 0) ⊆ Icc (1.275-baseP i β) 0 := by
    rw [zero_add]
    exact fun _ h => ⟨hz.trans h.1.le,h.2.trans (by norm_num [edge])⟩
  obtain ⟨h₁,h₂⟩ := tie_pressure ht hp hk hi ho ha hb hq hc hh hm hM
    measurableSet_Ioc measurableSet_Ioc he hf hn
  obtain ⟨h₃,h₄,_⟩ := pressure_range hb.weight hh
  have hD : 0 ≤ baseP i β+0.05 := by unfold pressGap at h₃;linarith only [h₃]
  exact ⟨(risk_sum hM hD h₃ h₄ n).trans h₁,
    le_trans (sub_le_sub (mul_le_mul_of_nonneg_left
        (dual_sum hM hD hn (80+n)) (sq_nonneg _)) le_rfl) h₂⟩

end Wits.Gaussian.V14.Geo.OuterTrial
