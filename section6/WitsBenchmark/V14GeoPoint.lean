/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoConvex_M
public import WitsBenchmark.V14GeoEnvelope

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
variable {θ A : ℝ}

def lossAt (θ y u : ℝ) := (θ-u)^2 * bell (y-u)

theorem loss_diff (θ z x : ℝ) : HasDerivAt (lossAt θ z)
    ((θ-x)*bell (z-x)*((θ-x)*(z-x)-2)) x := by
  have ht := (hasDerivAt_id' x).const_sub z
  refine HasDerivAt.congr_deriv (by simpa only [] using! (((hasDerivAt_id' x).const_sub θ).fun_pow 2).fun_mul ((bell_diff _).comp x ht)) (Eq.symm ?_)
  simp only [Function.comp_apply]
  ring

theorem loss_mono (ht : 0 ≤ θ) (hy : 0 ≤ y) (hh : 2 ≤ θ*y) :
    MonotoneOn (lossAt θ y) (Iic 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Iic _)
    (fun t _ => (loss_diff θ y t).continuousAt.continuousWithinAt)
    (fun t _ => (loss_diff θ y t).differentiableAt.differentiableWithinAt)
  intro x hx
  have he : x ≤ 0 := (show x ∈ Iic (0:ℝ) from interior_subset hx)
  rw [(loss_diff θ y x).deriv]
  have hθ : θ ≤ θ-x := by linarith
  have hz : y ≤ y-x := by linarith
  exact mul_nonneg (mul_nonneg (ht.trans hθ) (phi_pos 0 _).le)
    (sub_nonneg.mpr (hh.trans (mul_le_mul hθ hz hy (ht.trans hθ))))

theorem price_translation (a z θ u : ℝ) :
    (a+θ-u)^2 * φ u (a+z) = lossAt θ z (u-a) := by
  rw [lossAt,φ,bell,normalize,normalize]
  unfold W
  ring_nf

theorem left_fee (ht : 0.5 ≤ θ) (hy : 1.5 ≤ y) (hz : y ≤ z) (hh : 2 ≤ θ*y)
    (hu : u-a ≤ 0) :
    (a+θ-u)^2*φ u (a+z) ≤ θ^2*bell y := by
  have hs := le_trans hh (mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ θ))
  have hm := loss_mono (by linarith : 0 ≤ θ) (by linarith : 0 ≤ z) hs
  rw [price_translation]
  apply le_trans (hm hu (show 0 ∈ Iic (0:ℝ) from le_refl (0:ℝ)) hu)
  rw [lossAt,sub_zero,sub_zero]
  exact mul_le_mul_of_nonneg_left (bell_order (by linarith) hz) (sq_nonneg _)

theorem earlier_fee (ht : 0.5 ≤ θ) (hy : 1.5 ≤ y) (hz : y ≤ z) (hh : 2 ≤ θ*y)
    (hu : u-a ≤ -5.59) :
    (a+θ-u)^2*φ u (a+z) ≤ θ^2*(150*bell (y+5.59)) := by
  have hs := le_trans hh (mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ θ))
  have hm := loss_mono (by linarith : 0 ≤ θ) (by linarith : 0 ≤ z) hs
  have h1 : u-a ≤ 0 := by linarith
  rw [price_translation]
  apply le_trans (hm h1 (show -5.59 ∈ Iic (0:ℝ) by norm_num) hu)
  rw [lossAt,sub_neg_eq_add,sub_neg_eq_add,← mul_assoc]
  have h2 : (θ+5.59)^2 ≤ θ^2*150 := by nlinarith [sq_nonneg (θ-0.5)]
  exact mul_le_mul h2 (bell_order (by linarith) (by linarith)) (phi_pos 0 _).le (by positivity)

theorem active_fee (ht : 0.5 ≤ θ) (hu : u-a ∈ Icc (0:ℝ) 0.72) :
    (a+θ-u)^2 ≤ θ^2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [hu.2],by linarith [hu.1]⟩) _

theorem mixed_square (ha : 0 < A) (hb : 0 ≤ B) (v : ℝ) :
    (v*B/(A+B))^2*A+(v-v*B/(A+B))^2*B = v^2*harm A B := by
  have hh : 0 < A+B := by linarith
  rw [harm]
  field_simp
  ring

theorem crude_mix {P H : ℝ} (hp : 0 < P) (hq : 0 < q)
    (ha : P ≤ A) (hb : q ≤ B) (hl : -0.621 ≤ H) (hu : H ≤ v) :
    harm P q*(v-H)^2 ≤ (v+0.621)^2 * harm A B := by
  have h1 : harm P q ≤ harm A B := by
    apply le_trans (lower_harm hp hq.le ha)
    rw [show harm A q = harm q A by unfold harm;ring,show harm A B = harm B A by unfold harm;ring]
    exact lower_harm hq (hp.le.trans ha) hb
  rw [mul_comm (harm P q)]
  exact mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hu) (by linarith) 2)
    h1 (sum_harm hp hq.le).1 (sq_nonneg _)

end Wits.Gaussian.V14.Geo
