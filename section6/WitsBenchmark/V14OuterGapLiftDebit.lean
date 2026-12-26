/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapLiftLinear
public import WitsBenchmark.V14OuterGapLiftVertex

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {l u z y t : ℤ} {d x m : ℝ} {a : Entry}

theorem boost_range (cv : Bool) (hl : 0 ≤ l) (ht : 0 ≤ t)
    (hd : d ∈ Icc (q l) (q u)) (hx : x ∈ Icc (q z) (q y)) :
    fixedK (curvature l u z y t cv) ≤ boosted cv (q t) d x := by
  let N := -(2*max (l*y) (u*y) + u^2)
  have h₀ : 0 ≤ d := le_trans (by unfold q;positivity) hd.1
  have hm : x*d ≤ max (q l * q y) (q u * q y) := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hx.2 h₀).trans (sign_bounds hd).2
  have hs := pow_le_pow_left₀ h₀ hd.2 2
  have he : ex (e N) ≤ Real.exp (-(x*d+d^2/2)) := by
    apply (down _).trans
    apply Real.exp_le_exp.mpr
    unfold N
    unfold q at hm hs
    push_cast
    simp only [div_mul_div_comm,max_div_div_right (by norm_num : (0:ℝ) ≤ 1000*1000)] at hm
    linarith only [hs,hm]
  have h₁ := (coeff_range cv hx).1
  have h₂ := mul_le_mul_of_nonneg_left he (by unfold q;positivity : 0 ≤ q t)
  unfold fixedK curvature boosted q
  unfold marked at h₁
  unfold q ex N at h₂
  push_cast
  linarith only [h₁,h₂]

def charge (cv : Bool) (t d x m : ℝ) :=
  gaussianPDFReal 0 1 x * (slope cv d x*m-boosted cv t d x*m^2/2)

theorem debit_ok (cv : Bool) (hl : 0 ≤ l) (ht : 0 ≤ t) (hd : d ∈ Icc (q l) (q u))
    (hx : x ∈ Icc (q z) (q y)) (hm : Envelope (d+x) m) (hh : debit l u z y t cv a = true) :
    charge cv (q t) d x m ≤ amount a.price := by
  let K := curvature l u z y t cv
  let L := linear l u z (coeff z y cv true) cv true
  let U := linear l u y (coeff z y cv false) cv false
  simp only [debit,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨⟨hk,_⟩,hp⟩,h₁⟩,h₂⟩,hb⟩ := hh
  have hK : 0 < fixedK K := by unfold fixedK K;positivity
  have h₃ := boost_range cv hl ht hd hx
  have h₄ := linear_range cv hl hd hx
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (gaussianPDFReal_nonneg ..)) (density_high hx hp hb)
  have h₅ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (sq_nonneg m)) (by norm_num : (0:ℝ) ≤ 2)
  rcases le_total 0 m with hn | hn
  · exact (sub_le_sub (mul_le_mul_of_nonneg_right h₄.2 hn) h₅).trans
      (vertex_ok hd hx hm hK (by unfold fixedK;norm_num) h₂ hn)
  · have ha : amount (min L 0) ≤ slope cv d x := by
      exact le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_left L 0)) (by norm_num)) h₄.1
    apply (sub_le_sub (mul_le_mul_of_nonpos_right ha hn) h₅).trans
    apply unrestricted hK
    have he := Int.cast_le (R:=ℝ) |>.mpr h₁
    change (amount (min L 0))^2 ≤ 2*fixedK K*amount a.f
    unfold amount fixedK L K
    push_cast at he ⊢
    linarith only [he]

end Lift
end Gap

end Wits.Gaussian.V14.Outer
