/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgePairObserve

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint
open Parameters Reference Allocation SplitTotals Packet Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
variable {v l a b h : ℝ}
def mesh (a h : ℝ) (k : ℕ) := a + k*h
def bill (a h : ℝ) (n : ℕ) (f : ℝ → ℝ) :=
  ∑ k ∈ Finset.range n, f (mesh a h (k+1))

theorem sum_bins (F f : ℝ → ℝ) (n : ℕ) (hh : 0 ≤ h) (hb : mesh a h n = b)
    (hi : IntegrableOn F (Icc a b))
    (hrow : ∀ z : ℝ, a ≤ z-h → z ≤ b → f z ≤ ∫ y in (z-h)..z, F y) :
    bill a h n f ≤ ∫ y in Icc a b, F y := by
  have hm : Monotone (mesh a h) := fun _ _ hu =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) hh)
  have hz : mesh a h 0 = a := by simp [mesh]
  have hk (k : ℕ) : a ≤ mesh a h k := hz.ge.trans (hm (Nat.zero_le _))
  have hl (k : ℕ) (hkn : k < n) : mesh a h (k+1) ≤ b := (hm hkn).trans_eq hb
  have ht : ∀ k < n, IntervalIntegrable F volume (mesh a h k) (mesh a h (k+1)) :=
    fun k hk' => (intervalIntegrable_iff_integrableOn_Icc_of_le (hm (Nat.le_succ _))).mpr
      (hi.mono_set (Icc_subset_Icc (hk k) (hl k hk')))
  have ht' := intervalIntegral.sum_integral_adjacent_intervals ht
  rw [hz,hb] at ht'
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le ((hk n).trans_eq hb),←ht']
  refine Finset.sum_le_sum (fun k hkn => ?_)
  have he : mesh a h (k+1)-h = mesh a h k := by simp [mesh];ring
  have h₀ := hrow _ ((hk k).trans_eq he.symm) (hl k (Finset.mem_range.mp hkn))
  rw [he] at h₀
  exact h₀

def lowQuote (i : Bool) (l x v : ℝ) :=
  classical.k^2 * (v-x)^2 + bill 38 0.002 7500 (lowTerm i l v)
def highQuote (i : Bool) (l x v : ℝ) :=
  classical.k^2 * (v-x)^2 + bill 47 0.01 600 (highTerm i l v)

theorem low_quote (i : Bool) (x : ℝ) (hl : 0 ≤ l) (hv : v ∈ Icc (44.49:ℝ) 49.5) :
    lowQuote i l x v ≤ testPrice true (lowWindow i) l x v :=
  add_le_add le_rfl (sum_bins (loss (lowWindow i) l v) _ 7500 (by norm_num)
    (show mesh 38 0.002 7500 = 53 by norm_num [mesh]) (smooth_integrals (low_allowed i hv.2) hl).1
    (fun _ => low_bin i hl hv))

theorem high_quote (i : Bool) (x : ℝ) (hl : 0 ≤ l) (hv : v ∈ Icc (49.5:ℝ) 59) :
    highQuote i l x v ≤ testPrice true (highWindow i) l x v :=
  add_le_add le_rfl (sum_bins (loss (highWindow i) l v) _ 600 (by norm_num)
    (show mesh 47 0.01 600 = 53 by norm_num [mesh]) (smooth_integrals (high_allowed i hv.2) hl).1
    (fun _ => high_bin i hl hv))
end Wits.Gaussian.V14.RayProof.Midpoint
