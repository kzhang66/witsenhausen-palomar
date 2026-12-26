/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoHat
public import WitsBenchmark.V14GeoExpTail_M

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

def mix (a L U z : ℝ) := (1-(z-a)/0.1)*L + (z-a)/0.1*U

theorem hat_charge (hp : p.σ=5) (a L U : ℝ) :
    L*hatMass p a 1+U*hatMass p (a+0.1) (-1) =
    ∫ z in a..a+0.1, mix a L U z*dens p z := by
  let f (z : ℝ) := L*((1-(z-a)/0.1)*dens p z)
  let g (z : ℝ) := U*((z-a)/0.1*dens p z)
  have hc : Continuous (dens p) := continuous_iff_continuousAt.mpr fun t => (dens_diff hp t).continuousAt
  have h1 : Continuous f := by unfold f;fun_prop
  have h2 : Continuous g := by unfold g;fun_prop
  have hl : L*hatMass p a 1 = ∫ z in a..a+0.1, f z := by
    have he : (∫ t in (0:ℝ)..0.1, f (a+t)) = ∫ z in a..a+0.1, f z := by
      rw [intervalIntegral.integral_comp_add_left,add_zero]
    rw [← he,hatMass,← intervalIntegral.integral_const_mul]
    simp only [f,add_sub_cancel_left,one_mul]
  have hr : U*hatMass p (a+0.1) (-1) = ∫ z in a..a+0.1, g z := by
    have he : (∫ t in (0:ℝ)..0.1, g (a+0.1-t)) = ∫ z in a..a+0.1, g z := by
      rw [intervalIntegral.integral_comp_sub_left,sub_zero,add_sub_cancel_right]
    rw [← he,hatMass,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [g,neg_one_mul,← sub_eq_add_neg]
    ring
  rw [hl,hr,← intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t _
  unfold mix f g
  ring

set_option backward.isDefEq.respectTransparency false in
theorem source_integrable (p : Parameters) (hf : Integrable f p.source) :
    Integrable (fun x => f x * dens p x) := by
  rw [source,gaussianReal_of_var_ne_zero _ p.Vpos,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hf
  simpa only [dens,gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg ..),smul_eq_mul,
    mul_comm] using hf

theorem cell_charge (hp : p.σ=5) (hf : Integrable f p.source) (L U : ℝ)
    (hh : ∀ z ∈ Icc a (a+0.1), mix a L U z - 0.0001 ≤ f z) :
    L*hatMass p a 1+U*hatMass p (a+0.1) (-1) ≤
    ∫ z in a..a+0.1, (f z+0.0001)*dens p z := by
  rw [hat_charge hp]
  have h1 : Continuous (dens p) := continuous_iff_continuousAt.mpr fun t => (dens_diff hp t).continuousAt
  have h2 : Continuous (fun z => mix a L U z * dens p z) := by unfold mix;fun_prop
  have h3 := source_integrable p (f:=fun z => f z+0.0001) (hf.add (integrable_const _))
  apply intervalIntegral.integral_mono_on (by linarith) (h2.intervalIntegrable _ _) h3.intervalIntegrable
  intro z hz
  exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp (hh z hz)) (gaussianPDFReal_nonneg ..)

def sourceKnot (r : ℝ) (i : ℕ) := r+(i:ℝ)*0.1

theorem next_knot (r : ℝ) (n : ℕ) : sourceKnot r (n+1) = sourceKnot r n + 0.1 := by
  unfold sourceKnot
  rw [Nat.cast_succ]
  ring

def costs (p : Parameters) (r : ℝ) (q : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, (q i*hatMass p (sourceKnot r i) 1 + q (i+1)*hatMass p (sourceKnot r (i+1)) (-1))

def Interpolates (f : ℝ → ℝ) (r : ℝ) (q : ℕ → ℝ) :=
  ∀ i : ℕ, i < 80 → ∀ z ∈ Icc (sourceKnot r i) (sourceKnot r i + 0.1),
    mix (sourceKnot r i) (q i) (q (i+1)) z - 0.0001 ≤ f z

theorem total_cells {q : ℕ → ℝ} (hp : p.σ=5) (hf : Integrable f p.source)
    (hh : Interpolates f r q) {n : ℕ} (hn : n ≤ 80) :
    costs p r q n ≤ ∫ z in r..sourceKnot r n, (f z+0.0001)*dens p z := by
  have hi := source_integrable p (f:=fun z => f z+0.0001) (hf.add (integrable_const _))
  induction n with
  | zero => simp [costs,sourceKnot]
  | succ n ih =>
    rw [costs,Finset.sum_range_succ,next_knot,← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (b:=sourceKnot r n)) hi.intervalIntegrable]
    exact add_le_add (ih (by omega)) (cell_charge hp hf _ _ (hh n hn))

end Wits.Gaussian.V14.Geo
