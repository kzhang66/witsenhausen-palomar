/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndLevelFrequency_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Discrete
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
open Complex (I)
open scoped Interval
variable {F : ℂ → ℂ} {A B D c w : ℝ}

variable {M L : ℝ}

def periodicSum (F : ℂ → ℂ) (M x : ℝ) := ∑' n : ℤ, scale F M (x+n)

theorem periodic_grid (F : ℂ → ℂ) (M : ℝ) : Function.Periodic (periodicSum F M) 1 := by
  intro x
  unfold periodicSum
  convert (Equiv.addRight (1:ℤ)).tsum_eq (fun n : ℤ => scale F M (x+n)) using 1
  simp only [Equiv.coe_addRight,Int.cast_add,Int.cast_one]
  exact tsum_congr fun n => by rw [show x+1+(n:ℝ) = x+(n+1:ℝ) by ring]

theorem grid_major (h : Band F A B D) (hm : 0 < M) {x : ℝ} (hx : |x| ≤ L) (n : ℤ) :
    ‖scale F M (x+n)‖ ≤
    (M⁻¹*D * Real.exp (M^2+L)) * Real.exp (-1)^n.natAbs := by
  refine (scale_norm h hm _).trans ?_
  rw [mul_assoc (M⁻¹*D),←Real.exp_nat_mul,←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (translate_square hm hx n))
    (mul_nonneg (inv_nonneg.mpr hm.le) h.decay.le)

theorem grid_series (h : Band F A B D) (hm : 0 < M) (x : ℝ) :
    Summable (fun n : ℤ => scale F M (x+n)) := by
  exact .of_norm_bounded (geometric_pair _ _ (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ) < 0))).summable (grid_major h hm le_rfl)

theorem grid_continuous (h : Band F A B D) (hm : 0 < M) : Continuous (periodicSum F M) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let L := |x|+1
  have hc : ContinuousOn (periodicSum F M) {u | |u| < L} :=
    continuousOn_tsum (f:=fun n : ℤ => fun u : ℝ => scale F M (u+n))
      (fun n => ((scale_cont h M).comp (continuous_id.add continuous_const)).continuousOn)
      (geometric_pair _ _ (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ) < 0))).summable
      (fun n u hu => grid_major h hm (le_of_lt hu) n)
  exact hc.continuousAt ((isOpen_lt continuous_abs continuous_const).mem_nhds (by
    change |x| < |x| + 1
    linarith))

def circleSum (h : Band F A B D) (hm : 0 < M) : C(UnitAddCircle,ℂ) :=
  ⟨(periodic_grid F M).lift,by
    apply (continuous_coinduced_dom (f:=fun x : ℝ => (x:UnitAddCircle))).mpr
    exact grid_continuous h hm⟩

theorem circle_coe (h : Band F A B D) (hm : 0 < M) (x : ℝ) :
    circleSum h hm (x:UnitAddCircle) = periodicSum F M x :=
  (periodic_grid F M).lift_coe x

end Wits.Gaussian.V13.Discrete
