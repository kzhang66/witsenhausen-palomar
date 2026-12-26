/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14TraceCells_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Trace Packet
variable {p : Parameters} {T : ℝ → ℝ} {g u z z₀ p₀ A F w r : ℝ}

def zGrid (i : ℕ) : ℝ := -5+(i:ℝ)/200
def zCount (k : Fin 109) := 300+5*k.val
def zTrial (k : Fin 109) := zGrid (zCount k)
def traceSum (g p₀ : ℝ) (k : Fin 109) :=
  ∑ i ∈ Finset.range (zCount k),
    (1/200:ℝ)*rect14 g p₀ (zTrial k) (zGrid i) (zGrid (i+1))

theorem z_bounds (k : Fin 109) : zTrial k ∈ Icc (-3.5:ℝ) (-0.8) ∧
    zTrial k = -3.5+0.025*(k.val:ℝ) := by
  have hv : (k.val:ℝ) ≤ 108 := by exact_mod_cast (show k.val ≤ 108 by omega)
  unfold zTrial zGrid zCount
  push_cast
  exact ⟨⟨by linarith [Nat.cast_nonneg (α:=ℝ) k.val],by linarith⟩,by ring⟩

theorem z_subcell (k : Fin 109) {i : ℕ} (hi : i < zCount k) :
    zGrid i ≤ zGrid (i+1) ∧ zGrid (i+1) < 0 ∧ zGrid (i+1)-zGrid i = 1/200 := by
  have he : zGrid (i+1)-zGrid i = 1/200 := by simp only [zGrid,Nat.cast_add,Nat.cast_one];ring
  have hu : zGrid (i+1) ≤ zTrial k := by
    unfold zGrid zTrial
    unfold zGrid
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr hi) (by norm_num))
  exact ⟨by linarith,hu.trans_lt ((z_bounds k).1.2.trans_lt (by norm_num)),he⟩

theorem trace_sum_le (hg : 0 < g) (hp : 0 < p₀) (k : Fin 109) :
    traceSum g p₀ k ≤ Trace.lower g p₀ (zTrial k) := by
  have hh : ∀ i < zCount k, IntervalIntegrable (integrand14 g p₀ (zTrial k))
      volume (zGrid i) (zGrid (i+1)) :=
    fun _ h => integrable_cell hp (z_subcell k h).1 (z_subcell k h).2.1
  have he := intervalIntegral.sum_integral_adjacent_intervals hh
  rw [intervalIntegral.integral_of_le (by
    change zGrid 0 ≤ zTrial k
    exact le_trans (by norm_num [zGrid]) (z_bounds k).1.1),
    ←integral_Icc_eq_integral_Ioc,show zGrid 0 = -5 by norm_num [zGrid]] at he
  change traceSum g p₀ k ≤ ∫ z in Icc (-5:ℝ) (zGrid (zCount k)),
    integrand14 g p₀ (zTrial k) z
  rw [←he]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨ha,hb,hw⟩ := z_subcell k (Finset.mem_range.mp hi)
  rw [←hw]
  exact rect_bound hg hp ha hb

theorem actual_test (ht : Trace.pair p T) (ho : Opt (p.k^2) (R (p.fit T)) r u)
    (hg : 0 < g) (hgap : g ≤ u-leftSignal T r) (j : Fin 445) (k : Fin 109)
    {V : ℝ} (hv : R (p.fit T) u ≤ V) (hs : V < traceSum g (weightAt j) k) :
    Trace.U p.source (Iic r) T u (zTrial k) < g*weightAt j :=
  trial_fails ht ho hg hgap (z_bounds k).1 (weight_domain j).1.le hv
    (hs.trans_le (trace_sum_le hg (weight_domain j).1 k))

end Wits.Gaussian.V14
