/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Wits.Benchmark
public import WitsBenchmark.V14BridgeExplicitGap

@[expose] public section

/- Two passes suffice for the printed cost tolerance and the radius used
   in the action argument, if the stronger central quadratic is available.
   All premises are displayed. No phase or exterior computation is presumed
   proved by this module. -/
noncomputable section
namespace Wits.Gaussian.V14.TwoPass
open Fine Reference
set_option maxHeartbeats 2500000

theorem center_norm : dx^2 + dy^2 ≤ (3.225e-13)^2 := by
  norm_num [dx,dy,det,a',b,η,ζ]

variable {I j D J t V W A B : ℝ}

theorem ellipsoid (hc : j+sharp t V W ≤ D) (hr : I-j < 4.32112013e-23)
    (he : A ≤ J-D) :
    I-J + 1.045e-7*(t-2e-21/(2*1.045e-7))^2 +
      0.024*((V-dx)^2+(W-dy)^2) < 4.32139833e-23-A := by
  linarith only [exact_square t V W,exact_debit,fine_psd (V-dx) (W-dy),hc,hr,he]

theorem radius (hi : J ≤ I) (hc : j+sharp t V W ≤ D) (hr : I-j < 4.32112013e-23)
    (he : A ≤ J-D) (hb : 3.225e-13 ≤ B)
    (hn : 4.32139833e-23-A ≤ 0.024*(B-3.225e-13)^2) : size V W ≤ B := by
  have ht : (V-dx)^2 + (W-dy)^2 ≤ (B-3.225e-13)^2 := by
    linarith only [ellipsoid hc hr he,hi,hn,sq_nonneg (t-2e-21/(2*1.045e-7))]
  simpa only [add_sub_cancel] using
    triangle _ _ _ _ _ _ (by norm_num : (0:ℝ) ≤ 3.225e-13) (sub_nonneg.mpr hb) center_norm ht

theorem close (hi : J ≤ I) (hc : j+sharp t V W ≤ D) (hr : I-j < 4.32112013e-23)
    (h₀ : D ≤ J) (h₁ : size V W ≤ 4.276e-11 → 2*2.1503250588e-23 ≤ J-D)
    (h₂ : size V W ≤ 3.263e-12 → 2*2.1557988283e-23 ≤ J-D) :
    I-J < 9.8006734e-26 ∧ |t| < 9.685e-10 ∧ size V W ≤ 2.344e-12 := by
  have ha := h₁ (radius hi hc hr (sub_nonneg.mpr h₀) (by norm_num) (by norm_num))
  have he := h₂ (radius hi hc hr ha (by norm_num) (by norm_num))
  have hj : I-J+1.045e-7*(t-2e-21/(2*1.045e-7))^2 < 9.8006734e-26 := by
    linarith only [ellipsoid hc hr he,sq_nonneg (V-dx),sq_nonneg (W-dy)]
  refine ⟨?_,?_,radius hi hc hr he (by norm_num) (by norm_num)⟩
  · linarith only [hj,sq_nonneg (t-2e-21/(2*1.045e-7))]
  · rw [abs_lt]
    constructor <;> by_contra! hf
    · linarith only [hi,hj,hf,sq_nonneg (t+9.685e-10)]
    · linarith only [hi,hj,hf,sq_nonneg (t-9.685e-10)]

theorem use_original_radii (hi : J ≤ I) (hc : j+sharp t V W ≤ D)
    (hr : I-j < 4.32112013e-23) (h₀ : D ≤ J)
    (h₁ : Step V W J D 0 21503250588)
    (h₂ : Step V W J D 2.1503250588 21557988283) :
    I-J < 9.8006734e-26 ∧ |t| < 9.685e-10 ∧ size V W ≤ 2.344e-12 := by
  have hb : 4.276e-11 ≤ rad 0 := by
    unfold rad
    rw [add_comm,← sub_le_iff_le_add]
    apply Real.le_sqrt_of_sq_le
    norm_num
  have hb' : 3.263e-12 ≤ rad 2.1503250588 := by
    unfold rad
    rw [add_comm,← sub_le_iff_le_add]
    apply Real.le_sqrt_of_sq_le
    norm_num
  refine close hi hc hr h₀ (fun hv => ?_) (fun hv => ?_)
  · have hh := h₁ (hv.trans hb)
    norm_num at hh ⊢
    exact hh
  · have hh := h₂ (hv.trans hb')
    norm_num at hh ⊢
    exact hh

theorem classical_value (hi : ReferenceInterval benchmark)
    (hr : benchmark-j < 4.32112013e-23) (hc : j+sharp t V W ≤ D)
    (h₀ : D ≤ classical.optimum)
    (h₁ : Step V W classical.optimum D 0 21503250588)
    (h₂ : Step V W classical.optimum D 2.1503250588 21557988283) :
    4.32e-55 ≤ benchmark-classical.optimum ∧ benchmark-classical.optimum < 9.8006734e-26 ∧
    FineInterval classical.optimum ∧ |t| < 9.685e-10 ∧ size V W ≤ 2.344e-12 := by
  obtain ⟨hu,ht,hv⟩ := use_original_radii (sub_pos.mp eq_6_4_left).le hc hr h₀ h₁ h₂
  exact ⟨TailPair.eq_6_4_left_explicit,hu,fine_cost hi eq_6_4_left (by linarith only [hu]),ht,hv⟩

end Wits.Gaussian.V14.TwoPass
