/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterLimits

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Central Parameters
variable {p : Parameters} {r z d b f a g : ℝ}

theorem fine (hp : dens p z ≤ f) (hd : 0 ≤ d)
    (hb : (49.4-z)*z/25 = b) (hb' : 0 ≤ b)
    (ha : a ≤ Real.exp (-b)) (he : (1+b)*a ≤ 1) :
    charge p z d ≤ 0.08*d*f*(25/z)^2*(1-(1+b)*a) := by
  have hn : 0 ≤ dens p z := gaussianPDFReal_nonneg ..
  unfold charge
  rw [hb]
  exact le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left ha (by positivity)) _) (by positivity))
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity))
        (sq_nonneg _)) (sub_nonneg.mpr he))

theorem limit47 (hp : p.σ = 5) : 2*charge p 47 13.6 + 4.394e-23 < 3.06e-21 := by
  have h : (0.01097:ℝ) ≤ Real.exp (-4.512) := by
    have hi := exp_floor (-9024000) 10970000000000 (by decide +kernel)
    norm_num at hi ⊢
    exact hi
  have he := fine (dens47 hp) (by norm_num : (0:ℝ) ≤ 13.6) (by norm_num)
    (by norm_num) h (by norm_num)
  linarith only [he]

theorem limit485 (hp : p.σ = 5) : 2*charge p 48.5 11.2 + 4.394e-23 < 1.18e-22 := by
  have h : (0.1744:ℝ) ≤ Real.exp (-1.746) := by
    have hi := exp_floor (-3492000) 174400000000000 (by decide +kernel)
    norm_num at hi ⊢
    exact hi
  have he := fine (dens485 hp) (by norm_num : (0:ℝ) ≤ 11.2) (by norm_num)
    (by norm_num) h (by norm_num)
  linarith only [he]

theorem mills (hp : p.σ = 5) (hr : r ≤ 49.4) :
    r*(Q p r-Q p 49.4) ≤ 25*dens p r := by
  have hc := continuous_dens hp
  have hd (x : ℝ) : HasDerivAt (fun y => (-25)*dens p y) (x*dens p x) x := by
    convert (source_d hp x).const_mul (-25) using 1
    ring
  have hh : p.source.real (Ioc r 49.4) = Q p r - Q p 49.4 := by
    rw [←Ioi_diff_Ioi,measureReal_diff (Ioi_subset_Ioi hr) measurableSet_Ioi]
    rfl
  rw [←hh,mul_comm,←smul_eq_mul,←setIntegral_const,integrate_density p _ hr]
  have hi : IntervalIntegrable (fun x => x*dens p x) volume r 49.4 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  refine le_trans (b:=∫ x in r..49.4, x*dens p x)
    (intervalIntegral.integral_mono_on hr (Continuous.intervalIntegrable (by fun_prop) _ _) hi ?_) ?_
  · intro x hx
    exact mul_le_mul_of_nonneg_right hx.1 (gaussianPDFReal_nonneg ..)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi]
  linarith only [show 0 ≤ dens p 49.4 from gaussianPDFReal_nonneg ..]

theorem small (hp : p.σ = 5) (hr : 40.36 ≤ r) : Q p r ≤ 3.54e-16 := by
  have h₁ := (div_lt_iff₀ (Q_pos _ _)).mp (Q_small hp)
  have h₂ : Q p 40.99 ≤ Q p 40.36 := measureReal_mono (Ioi_subset_Ioi (by norm_num))
  have h₃ : Q p r ≤ Q p 40.36 := measureReal_mono (Ioi_subset_Ioi hr)
  linarith only [h₁,h₂,h₃,mills hp (by norm_num : (40.36:ℝ) ≤ 49.4),dens4036 hp]
end Debit

end Wits.Gaussian.V14.Outer
