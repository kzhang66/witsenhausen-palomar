/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracLeg

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Charge
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Packet TableBound
variable {u c s : ℝ} {p : Parameters}

def Leg.exactBill (F : Leg a b g m n l r) (z : ℝ) := ∫ t in l..r, F.integrand z t

theorem leg_blend (ha : 0 < a) (hb : b=a+0.04) (hw : w ∈ Icc (0:ℝ) 1)
    (he : g=(1-w)*a+w*b) (hl : l < r) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (F G : Leg a b g m n l r)
    (hi : IntervalIntegrable (bill false g m n) volume l r) :
    (1-w)*F.exactBill a+w*G.exactBill b ≤ ∫ t in l..r, bill false g m n t := by
  have hv : 0 ≤ b := by linarith
  have h1 := ((continuous_const (y:=1-w)).fun_mul (F.cont a)).intervalIntegrable (μ:=volume) l r
  have h2 := ((continuous_const (y:=w)).fun_mul (G.cont b)).intervalIntegrable (μ:=volume) l r
  have hh (t : ℝ) (ht : t ∈ Icc l r) :
      (1-w)*F.integrand a t+w*G.integrand b t ≤ bill false g m n t := by
    exact frozen_bound (mul_nonneg hm (ladder_pos _).1.le) (mul_nonneg hn (weight_pos _ _).le)
      ha hb hw he le_rfl (F.safe ha ha.le ht) (G.safe ha hv ht)
  have h3 := intervalIntegral.integral_mono_on hl.le (h1.add h2) hi hh
  rw [intervalIntegral.integral_add h1 h2,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h3
  exact h3

def point (N i : ℕ) := (i:ℝ)/N

theorem cell_bounds {N i : ℕ} (hi : i < N) :
    0 ≤ point N i ∧ point N i < point N (i+1) ∧ point N (i+1) ≤ 1 := by
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold point
  refine ⟨by positivity,div_lt_div_of_pos_right ?_ hN,(div_le_one hN).mpr ?_⟩
  · exact_mod_cast Nat.lt_succ_self _
  exact_mod_cast hi

theorem mesh_sum {N : ℕ} (hN : 0 < N) (hi : IntegrableOn f (Ioo 0 1))
    (A : ℕ → ℝ) (hA : ∀ i, i < N →
      IntervalIntegrable f volume (point N i) (point N (i+1)) →
      A i ≤ ∫ t in point N i..point N (i+1), f t) :
    ∑ i ∈ Finset.range N, A i ≤ ∫ t in Ioo (0:ℝ) 1, f t := by
  have hh (i : ℕ) (h : i < N) : IntervalIntegrable f volume (point N i) (point N (i+1)) := by
    obtain ⟨hl,he,hr⟩ := cell_bounds h
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le he.le).mpr
      (hi.mono_set (Ioo_subset_Ioo hl hr))
  refine le_trans (Finset.sum_le_sum fun i h => hA i (Finset.mem_range.mp h)
    (hh i (Finset.mem_range.mp h))) (le_of_eq ?_)
  rw [intervalIntegral.sum_integral_adjacent_intervals hh,
    show point N 0=0 by simp [point],show point N N=1 by unfold point;exact div_self (by positivity),
    intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]

end Wits.Gaussian.Local.Charge
