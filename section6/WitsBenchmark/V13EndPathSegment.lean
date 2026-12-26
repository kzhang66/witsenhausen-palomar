/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathSeparated

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

def exponential (x : ℝ) := Real.exp (3.3*(x-1.4))
def negativeB (x : ℝ) := min (testB x) 0 * exponential x
def loB (x : ℝ) := x^2*(1-x/5.5)^2-1

theorem connected_integral {f g : ℝ → ℝ} {x z : ℝ} (hx : x ≤ z)
    (hg : Continuous g) (he : ∀ y ∈ Ioo x z, f y = g y) :
    IntervalIntegrable f volume x z := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx]
  refine (hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy using (he y hy).symm

theorem integrated_line {l r d b : ℝ} :
    (∫ x in l..r, (d*x+b)*exponential x) =
      (d*r+b-d/3.3)*exponential r/3.3-(d*l+b-d/3.3)*exponential l/3.3 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun x => (d*x+b-d/3.3)*exponential x/3.3)
  · intro x _
    have hv := (hasDerivAt_id' x)
    refine HasDerivAt.congr_deriv ((((((hv.const_mul d).add_const b).sub_const (d/3.3)).mul
      (((hv.sub_const 1.4).const_mul 3.3).exp)).div_const 3.3)) ?_
    unfold exponential
    ring
  · exact Continuous.intervalIntegrable (by unfold exponential;fun_prop) _ _

theorem neg_integrable :
    IntervalIntegrable negativeB volume 0 0.8 ∧
    IntervalIntegrable negativeB volume 0.8 1.16 ∧ IntervalIntegrable negativeB volume 1.16 1.4 ∧
    IntervalIntegrable testB volume 1.4 1.8 := by
  have hm {x z : ℝ} (h : x ≤ z) (hx : 0.8 ≤ x) :
      IntervalIntegrable negativeB volume x z :=
    connected_integral (g:=fun y => min (sep y) 0 * exponential y) h
      (by unfold sep plane exponential;fun_prop)
      (fun y hy => by rw [negativeB,testB,if_neg (not_lt.mpr (hx.trans hy.1.le))])
  refine ⟨?_,hm (by norm_num) le_rfl,hm (by norm_num) (by norm_num),?_⟩
  · exact connected_integral (g:=fun y => min (loB y) 0 * exponential y) (by norm_num)
      (by unfold loB exponential;fun_prop)
      (fun y hy => by rw [negativeB,testB,if_pos hy.2];rfl)
  · exact connected_integral (g:=sep) (by norm_num) (by unfold sep plane;fun_prop)
      (fun y hy => by rw [testB,if_neg (by linarith [hy.1])])

theorem sep_increase {x z : ℝ} (hx : 0 ≤ x) (he : x ≤ z) (hz : z ≤ 2.75) :
    sep x ≤ sep z := by
  have hl : (5.5:ℝ) ≤ 5.5 := le_rfl
  rw [sep,sep,←project _ _ hl,←project _ _ hl]
  exact fixed_increase hl hx he (by linarith)

end Wits.Gaussian.V13.FixedPath
