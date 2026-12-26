/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPocketCells

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low Low.Rise Low.Incoming
open Parameters Trace
open TableBound hiding val point
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} {f : Spec}
variable {i j : ℕ} {q u h : ℤ}

theorem tail_shape (hw : 0 ≤ w) (hc : w ≤ 0.52)
    (hb : s.back ≤ 2*w) (hz : 8 ≤ z) :
    ell s w z ≤ 3*z^4 := by
  have hz0 : 0 ≤ z := by linarith only [hz]
  have hp : 0 < s.dist-2*w := by linarith only [s.far,hc]
  have h1 : 0 ≤ s.dist-s.back-w^2/(s.dist-2*w) := by
    rw [sub_nonneg,div_le_iff₀ hp]
    have h2 : w ≤ s.dist-2*w := by linarith only [hc,s.far]
    rw [sq]
    exact mul_le_mul (by linarith only [hb,h2]) h2 hw (by linarith only [hb,hp])
  have hh : 0 ≤ C z := le_trans (by norm_num [C] : 0 ≤ C 1)
    (C_le zero_le_one (by linarith only [hz]))
  have h2 : z-C z*(s.dist-s.back-w^2/(s.dist-2*w)-z) ≤ z^3 := by
    have ha := mul_nonneg hh h1
    unfold C at ha ⊢
    linarith only [ha,mul_nonneg hz0 (sub_nonneg.mpr
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) hz 2)),hz]
  rw [ell,sideLoss,if_neg (by linarith only [hz] : ¬z < 1),facing]
  refine le_trans (mul_le_mul (max_le h2 (by positivity))
    (show L s w z ≤ 3*z from (min_le_left _ _).trans (by linarith only [hz]))
    (L_nonnegative s hw hz0) (by positivity)) (le_of_eq ?_)
  ring

theorem tail_const : 3*8^4*(0.4:ℝ) ≤ 0.000001*exp 32 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (by linarith only [Real.exp_one_gt_d9] : 2.7 ≤ exp 1) 32
  rw [← Real.exp_nat_mul] at h
  norm_num at h;linarith only [h]

theorem tail_gauss (hz : 8 ≤ z) :
    3*z^4*bell z ≤ 0.000001*exp (8-z) := by
  have h0 : 0 ≤ z := by linarith only [hz]
  have hx : z^4 ≤ 8^4*exp (4*(z-8)) := by
    have h : z ≤ 8*exp (z-8) := by linarith only [hz,Real.add_one_le_exp (z-8)]
    have hp := pow_le_pow_left₀ h0 h 4
    rw [mul_pow,← Real.exp_nat_mul] at hp
    norm_num at hp ⊢;exact hp
  have he : bell z ≤ 0.4*exp (-(z^2/2)) := by
    rw [bell_eq,Quad.shape]
    exact mul_le_mul_of_nonneg_right (by linarith only [factor_both.2]) (Real.exp_pos _).le
  calc
    3*z^4*bell z ≤ 3*(8^4*exp (4*(z-8)))*(0.4*exp (-(z^2/2))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num)) he (gaussianPDFReal_nonneg ..) (by positivity)
    _ = 3*8^4*0.4*exp (4*(z-8))*exp (-(z^2/2)) := by ring
    _ ≤ 0.000001*exp 32*exp (4*(z-8))*exp (-(z^2/2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right tail_const (Real.exp_pos _).le)
        (Real.exp_pos _).le
    _ ≤ 0.000001*exp (8-z) := by
      rw [mul_assoc 0.000001,← Real.exp_add,mul_assoc,← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by linarith only [hz,sq_nonneg (z-8)])) (by norm_num)

def expense (s : Side) (w z : ℝ) := (Ioi (0:ℝ)).indicator (ell s w) z * bell z

theorem expense_int (s : Side) (hw : 0 < w) (hc : w ≤ 0.52) : Integrable (expense s w) :=
  (Resolution.unit_pdf _).1.mp ((ell_int s hw hc).integrable_indicator measurableSet_Ioi)

theorem tail_integral (hw : 0 < w) (hc : w ≤ 0.52) (hb : s.back ≤ 2*w) :
    (∫ z in Ioi (8:ℝ), expense s w z) ≤ 0.000001 := by
  have he : (∫ z in Ioi (8:ℝ), expense s w z) ≤ ∫ z in Ioi (8:ℝ), 0.000001*exp 8*exp (-z) := by
    apply setIntegral_mono_on (expense_int s hw hc).integrableOn
      ((integrableOn_exp_neg_Ioi _).const_mul _) measurableSet_Ioi
    intro z hz
    have h0 := (mem_Ioi.mp hz).le
    rw [expense,indicator_of_mem (show z ∈ Ioi (0:ℝ) by
      rw [mem_Ioi];linarith only [h0]),mul_assoc 0.000001,← Real.exp_add,← sub_eq_add_neg]
    exact (mul_le_mul_of_nonneg_right (tail_shape hw.le hc hb h0)
      (show 0 ≤ bell z from gaussianPDFReal_nonneg ..)).trans (tail_gauss h0)
  rw [integral_const_mul,integral_exp_neg_Ioi,mul_assoc,← Real.exp_add,add_neg_cancel,
    Real.exp_zero,mul_one] at he
  exact he

end Wits.Gaussian.Local.Scatter.Narrow
