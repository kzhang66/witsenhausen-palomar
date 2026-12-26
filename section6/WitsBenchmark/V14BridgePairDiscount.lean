/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgePairSum

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint
open Parameters Reference Allocation SplitTotals Packet Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
variable {a b u t r v g d : ℝ}

theorem inverse_blend (hb : 0 < b) (ha : b ≤ a) (hr : a ≤ 1.022*b)
    (ht : t ∈ Icc (0:ℝ) 1) :
    0.99987*blend t a⁻¹ b⁻¹ ≤ (blend t a b)⁻¹ := by
  have h₁ := hb.trans_le ha
  have h₂ : b ≤ blend t a b := by
    unfold blend;linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha)]
  have h₃ := hb.trans_le h₂
  have hs : t*(1-t)*(a-b)^2 ≤ 0.000121*(a*b) := by
    have hu : (a-b)^2 ≤ (0.022*b)^2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr ha) (by linarith only [hr]) 2
    have hv : t*(1-t) ≤ 1/4 := by nlinarith only [sq_nonneg (t-1/2)]
    apply (mul_le_mul hv hu (sq_nonneg _) (by norm_num)).trans
    linarith only [mul_le_mul_of_nonneg_right ha hb.le]
  rw [←one_div (blend t a b),le_div_iff₀ h₃]
  have he : blend t a⁻¹ b⁻¹ * blend t a b =
      1 + (t*(1-t)*(a-b)^2)/(a*b) := by
    unfold blend
    field_simp
    ring
  have hl : t*(1-t)*(a-b)^2/(a*b) ≤ 0.000121 := (div_le_iff₀ (mul_pos h₁ hb)).mpr hs
  rw [mul_assoc,he]
  linarith only [hl]

theorem mix_rate (hg : 0 < g) (hd : 0 < d)
    (hb : 0 < b) (ha : b ≤ a) (hr : a ≤ 1.022*b) (ht : t ∈ Icc (0:ℝ) 1) :
    0.99987*blend t (rate d g a) (rate d g b) ≤ rate d g (blend t a b) := by
  have h₁ : 0 < g+b*d := add_pos hg (mul_pos hb hd)
  have h₂ : g+b*d ≤ g+a*d := add_le_add le_rfl (mul_le_mul_of_nonneg_right ha hd.le)
  have h₃ : g+a*d ≤ 1.022*(g+b*d) := by linarith only [hg,mul_le_mul_of_nonneg_right hr hd.le]
  have hi := inverse_blend h₁ h₂ h₃ ht
  rw [show blend t (g+a*d) (g+b*d) = g+blend t a b*d by unfold blend;ring] at hi
  unfold rate
  simp only [div_eq_mul_inv]
  rw [show blend t (d*g*(g+a*d)⁻¹) (d*g*(g+b*d)⁻¹) =
    d*g*blend t (g+a*d)⁻¹ (g+b*d)⁻¹ by unfold blend;ring,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi (mul_pos hd hg).le

theorem rate_down (hg : 0 < g) (hd : 0 < d) (hu : 0 ≤ u) (ha : u ≤ a) :
    rate d g a ≤ rate d g u := by
  have hh := add_pos_of_pos_of_nonneg hg (mul_nonneg hu hd.le)
  exact div_le_div_of_nonneg_left (mul_pos hd hg).le hh
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha hd.le))
end Wits.Gaussian.V14.RayProof.Midpoint
