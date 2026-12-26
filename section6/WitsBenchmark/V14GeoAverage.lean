/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoHatCells

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

theorem zero_knot (r : ℝ) : sourceKnot r 0 = r := by simp [sourceKnot]

theorem last_knot (r : ℝ) : sourceKnot r 80 = r+8 := by
  unfold sourceKnot
  norm_num

theorem source_interval (p : Parameters) (f : ℝ → ℝ) (r : ℝ) :
    (∫ z in r..r+8, f z*dens p z) = ∫ z in Ioc r (r+8), f z ∂p.source := by
  rw [intervalIntegral.integral_of_le (by linarith),← integral_indicator measurableSet_Ioc,
    ← integral_indicator measurableSet_Ioc,source,integral_gaussianReal_eq_integral_smul p.Vpos]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ Ioc r (r+8) <;> simp [hz,dens,mul_comm]

variable {q : ℕ → ℝ}

theorem average_bound (hp : p.σ=5) (hf : Integrable f p.source) (h0 : ∀ z, 0 ≤ f z)
    (hh : Interpolates f r q) : costs p r q 80 / tail p r - 0.0001 ≤
      ∫ z, f z ∂ProbabilityTheory.cond p.source (Ioi r) := by
  have h8 := total_cells hp hf hh (n:=80) le_rfl
  rw [last_knot,source_interval p (fun z => f z+0.0001)] at h8
  have hi := hf.add (integrable_const (0.0001:ℝ))
  have ht : (∫ z in Ioc r (r+8), f z+0.0001 ∂p.source) ≤
      ∫ z in Ioi r, f z+0.0001 ∂p.source :=
    setIntegral_mono_set hi.integrableOn (.of_forall fun z => add_nonneg (h0 z) (by norm_num))
      (.of_forall fun _ h => h.1)
  have he := h8.trans ht
  rw [integral_add hf.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul] at he
  rw [conditional_formula,sub_le_iff_le_add,div_le_iff₀ (tpos p r),add_mul,
    div_mul_cancel₀ _ (tpos p r).ne']
  rw [mul_comm (0.0001:ℝ),tail]
  exact he

def hatBoth (p : Parameters) (z : ℝ) := hatMass p z (-1)+hatMass p z 1

theorem cost_split (p : Parameters) (r : ℝ) (q : ℕ → ℝ) (n : ℕ) :
    costs p r q (n+1) =
      q 0 * hatMass p r 1 +
      (∑ i ∈ Finset.range n, q (i+1) * hatBoth p (sourceKnot r (i+1))) +
      q (n+1) * hatMass p (sourceKnot r (n+1)) (-1) := by
  induction n with
  | zero => simp [costs,zero_knot]
  | succ n ih =>
    rw [costs,Finset.sum_range_succ,← costs,ih,Finset.sum_range_succ]
    unfold hatBoth
    ring

def minRatio (p : Parameters) (a b : ℝ) (n : ℕ) :=
  min (dens p (sourceKnot a n)/tail p a) (dens p (sourceKnot b n)/tail p b)

theorem zero_ratio (hp : p.σ=5) (hr : r ∈ Icc a b) (hu : r ≤ 11.4+4.2) :
    fullWeight*(0.977/2)*minRatio p a b 0 ≤ hatMass p r 1/tail p r := by
  have ht := density_endpoint hp 0 hr
  rw [add_zero,add_zero,add_zero] at ht
  rw [minRatio,zero_knot,zero_knot]
  apply le_trans (mul_le_mul_of_nonneg_left ht
    (by norm_num [fullWeight] : 0 ≤ fullWeight*(0.977/2)))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (left_knot hp hu) (tpos p _).le

theorem last_ratio (hp : p.σ=5) (hr : r ∈ Icc a b) (hl : 0 ≤ r) :
    fullWeight/2*minRatio p a b 80 ≤ hatMass p (sourceKnot r 80) (-1)/tail p r := by
  rw [minRatio,last_knot,last_knot,last_knot]
  apply le_trans (mul_le_mul_of_nonneg_left (density_endpoint hp 8 hr)
    (by norm_num [fullWeight] : 0 ≤ fullWeight/2))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (right_knot hp (by linarith)) (tpos p _).le

def lowerTable (p : Parameters) (a b : ℝ) (q : ℕ → ℝ) :=
  q 0 * (fullWeight*(0.977/2)*minRatio p a b 0) +
    (∑ i ∈ Finset.range 79, q (i+1) * (fullWeight*minRatio p a b (i+1))) +
    q 80 * (fullWeight/2*minRatio p a b 80) - 0.0001

theorem lower_average (hp : p.σ=5) (hf : Integrable f p.source) (h0 : ∀ z, 0 ≤ f z)
    (hr : r ∈ Icc a b) (hd : r ∈ Icc (0:ℝ) (11.4+4.2))
    (hq : ∀ i ≤ 80, 0 ≤ q i) (hh : Interpolates f r q) :
    lowerTable p a b q ≤ ∫ z, f z ∂ProbabilityTheory.cond p.source (Ioi r) := by
  refine le_trans ?_ (average_bound hp hf h0 hh)
  rw [lowerTable,show 80 = 79+1 from rfl,cost_split,add_div,add_div,Finset.sum_div]
  refine sub_le_sub ?_ le_rfl
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (zero_ratio hp hr hd.2) (hq _ (by decide))
  · apply Finset.sum_le_sum
    intro i hi
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (hq _ (le_trans (Finset.mem_range.mp hi) (by decide)))
    exact hat_endpoint hp hr (((i+1:ℕ):ℝ)*0.1)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (last_ratio hp hr hd.1) (hq 80 le_rfl)

end Wits.Gaussian.V14.Geo
