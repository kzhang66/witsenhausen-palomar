/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14AdjacentTilt_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
open Packet

def meetCoef (d : ℝ) := 0.1*(1-(4+d^2)/9600)

theorem meet_int (ht : 0 < t) (d : ℝ) : Integrable (meet d t) :=
  integrated (P₀:=φ 0) (by unfold φ gaussianPDFReal;fun_prop) (phi_pos 0) d ht.le

theorem meet_cont (ht : 0 < t) (d : ℝ) : Continuous (meet d t) := by
  have h0 (x : ℝ) : Continuous (φ x) := by unfold φ gaussianPDFReal;fun_prop
  exact ((h0 0).mul (continuous_const.mul (h0 d))).div
    ((h0 0).add (continuous_const.mul (h0 d)))
    (fun y => (add_pos (phi_pos 0 y) (mul_pos ht (phi_pos d y))).ne')

theorem poly_pair (d : ℝ) :
    (∫ u in (0:ℝ)..0.05, 1-(1+d^2/4)*u^2/2) = meetCoef d/2 := by
  let F := fun u : ℝ => u-(1+d^2/4)*u^3/6
  have h (u : ℝ) : HasDerivAt F (1-(1+d^2/4)*u^2/2) u := by
    convert (hasDerivAt_id' u).sub ((((hasDerivAt_id' u).pow 3).const_mul (1+d^2/4)).div_const 6) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h u)
    ((show Continuous (fun u : ℝ => 1-(1+d^2/4)*u^2/2) by fun_prop).intervalIntegrable _ _)]
  unfold F meetCoef
  ring

theorem meet_charge (ht : 0 < t) (d z : ℝ) :
    meetCoef d * meet d t z ≤ ∫ x in z-0.05..z+0.05, meet d t x := by
  have h := meet_cont ht d
  have h1 : Continuous (fun u => meet d t (z+u)) := by fun_prop
  have h2 : Continuous (fun u => meet d t (z-u)) := by fun_prop
  have h3 : Continuous (fun u : ℝ => 2*meet d t z*(1-(1+d^2/4)*u^2/2)) := by fun_prop
  have h4 := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ) ≤ 0.05)
    (h3.intervalIntegrable _ _) ((h1.fun_add h2).intervalIntegrable _ _)
    (fun u _ => paired_meet ht d z u)
  rw [intervalIntegral.integral_const_mul,poly_pair,
    intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_left,intervalIntegral.integral_comp_sub_left,
    add_zero,sub_zero,add_comm (∫ x in z..z+0.05, meet d t x),
    intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable _ _)
      (h.intervalIntegrable _ _)] at h4
  linarith only [h4]

def midPoint (d : ℝ) (n : ℕ) := d/2 + (n:ℝ)/10 - 2.45
def meetStart (d : ℝ) := d/2 - 2.5

theorem charge_sum (ht : 0 < t) (d : ℝ) (N : ℕ) :
    meetCoef d * (∑ n ∈ Finset.range N, meet d t (midPoint d n)) ≤
      ∫ x in meetStart d..meetStart d+N/10, meet d t x := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h := meet_charge ht d (midPoint d n)
    rw [show midPoint d n-0.05 = meetStart d+n/10 by unfold midPoint meetStart;ring,
      show midPoint d n+0.05 = meetStart d+(↑(n+1:ℕ):ℝ)/10 by unfold midPoint meetStart;push_cast;ring] at h
    rw [Finset.sum_range_succ,mul_add,← intervalIntegral.integral_add_adjacent_intervals
      ((meet_int ht d).intervalIntegrable (b:=meetStart d+n/10))
      (meet_int ht d).intervalIntegrable]
    exact add_le_add ih h

theorem overlap_sum (ht : 0 < t) (d : ℝ) :
    meetCoef d * (∑ n ∈ Finset.range 50, meet d t (midPoint d n)) ≤ overlap d t := by
  have h := charge_sum ht d 50
  rw [intervalIntegral.integral_of_le (by norm_num)] at h
  exact h.trans (setIntegral_le_integral (meet_int ht d) (.of_forall fun z => (meet_pos ht d z).le))

end Wits.Gaussian.V14.Geo
