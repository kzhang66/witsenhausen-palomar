/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracFlux
public import Wits.BoxPrice
public import Wits.ResolutionScale

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters TableBound
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

theorem cut_area (hk : 0 < k) (m x : ℝ) :
    (∫ y, (Iic x).indicator (flux k m) y) =
      (sqrt k)⁻¹ * TableBound.Q (sqrt k*(m-x)) := by
  have hp := Real.sqrt_pos.mpr hk
  let b := sqrt k*(m-x)
  let G := (Ici b).indicator bell
  have hi : (∫ y, G y) = TableBound.Q b := by
    have h := (Resolution.unit_pdf ((Ici b).indicator (fun _ => (1:ℝ)))).2
    rw [integral_indicator measurableSet_Ici,setIntegral_const,smul_eq_mul,mul_one] at h
    refine Eq.trans ?_ h.symm
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ Ici b <;> simp [G,hy]
  have he : (Iic x).indicator (flux k m) = fun y => G (sqrt k*(m-y)) := by
    funext y
    have h1 : sqrt k*(m-y) ∈ Ici b ↔ y ≤ x := by
      rw [mem_Ici,show b = sqrt k*(m-x) from rfl,mul_le_mul_iff_of_pos_left hp,sub_le_sub_iff_left]
    have h2 : flux k m y = bell (sqrt k*(m-y)) := by
      rw [bell,normalize,W,flux,zero_sub,neg_sq,mul_pow,Real.sq_sqrt hk.le]
    by_cases hy : y ≤ x
    · rw [indicator_of_mem (mem_Iic.mpr hy),h2]
      exact (indicator_of_mem (h1.mpr hy) bell).symm
    rw [indicator_of_notMem (mt mem_Iic.mp hy)]
    exact (indicator_of_notMem (mt h1.mp hy) bell).symm
  rw [he,integral_sub_left_eq_self (fun y => G (sqrt k*y)) volume m,
    Measure.integral_comp_mul_left,hi,smul_eq_mul,abs_of_pos (inv_pos.mpr hp)]

theorem cut_bound (hk : 0 < k) (hx : A ≤ sqrt k*(m-x))
    (hh : TableBound.Q A ≤ H) :
    (∫ y, (Iic x).indicator (flux k m) y) ≤ (sqrt k)⁻¹*H := by
  rw [cut_area hk]
  exact mul_le_mul_of_nonneg_left ((measureReal_mono (Ici_subset_Ici.mpr hx)).trans hh)
    (by positivity)

set_option maxRecDepth 10000
theorem guardQ0 : TableBound.Q 4.1 ≤ 0.00003 := by
  have h0 : val 410000 = 4.1 := by norm_num [val,unit]
  have hh : upperQ 410000 ≤ 30000000000 := by decide +kernel
  have h := (Q_box _).2.trans ((Int.cast_le (R := ℝ)).mpr hh)
  rw [h0] at h
  norm_num [TableBound.P,prec] at h
  linarith only [h]

theorem guardQ1 : TableBound.Q 3.4 ≤ 0.0004 := by
  have h0 : val 340000 = 3.4 := by norm_num [val,unit]
  have hh : upperQ 340000 ≤ 400000000000 := by decide +kernel
  have h := (Q_box _).2.trans ((Int.cast_le (R := ℝ)).mpr hh)
  rw [h0] at h
  norm_num [TableBound.P,prec] at h
  linarith only [h]

theorem guardQ2 : TableBound.Q 2.98 ≤ 0.0016 := by
  have h0 : val 298000 = 2.98 := by norm_num [val,unit]
  have hh : upperQ 298000 ≤ 1600000000000 := by decide +kernel
  have h := (Q_box _).2.trans ((Int.cast_le (R := ℝ)).mpr hh)
  rw [h0] at h
  norm_num [TableBound.P,prec] at h
  linarith only [h]

theorem guardQ3 : TableBound.Q 2.4 ≤ 0.009 := by
  have h0 : val 240000 = 2.4 := by norm_num [val,unit]
  have hh : upperQ 240000 ≤ 9000000000000 := by decide +kernel
  have h := (Q_box _).2.trans ((Int.cast_le (R := ℝ)).mpr hh)
  rw [h0] at h
  norm_num [TableBound.P,prec] at h
  linarith only [h]

theorem guardQ4 : TableBound.Q 1.82 ≤ 0.035 := by
  have h0 : val 182000 = 1.82 := by norm_num [val,unit]
  have hh : upperQ 182000 ≤ 35000000000000 := by decide +kernel
  have h := (Q_box _).2.trans ((Int.cast_le (R := ℝ)).mpr hh)
  rw [h0] at h
  norm_num [TableBound.P,prec] at h
  linarith only [h]

theorem guardQ5 : TableBound.Q 5 ≤ 0.00001 := by
  have h0 : val 500000 = 5 := by norm_num [val,unit]
  have hh : upperQ 500000 ≤ 10000000000 := by decide +kernel
  have h := (Q_box _).2.trans ((Int.cast_le (R := ℝ)).mpr hh)
  rw [h0] at h
  norm_num [TableBound.P,prec] at h
  linarith only [h]

end Wits.Gaussian.Local.Low
