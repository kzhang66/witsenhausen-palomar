/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgePairRate

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint
open Parameters Reference Allocation SplitTotals Packet Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
variable {c v r l a : ℝ}
def reciprocalOK (p : ℝ → ℝ) (c r : ℝ) :=
  credit r * ((p (c+r))⁻¹+(p (c-r))⁻¹) ≤ 2 * (p c)⁻¹

theorem inv_shift (v c r : ℝ) :
    (φ v (c+r))⁻¹ = Real.exp (r^2/2+(c-v)*r) * (φ v c)⁻¹ := by
  have he : φ v (c+r) = φ v c * Real.exp (-(r^2/2+(c-v)*r)) := by
    simp only [φ,gaussianPDFReal_def,NNReal.coe_one]
    rw [mul_assoc _ (Real.exp _) (Real.exp _),←Real.exp_add]
    congr 2
    ring
  rw [he,mul_inv_rev,Real.exp_neg,inv_inv]

theorem gaussian_pair (hr : |r| ≤ 0.005) (hz : |c-v| ≤ 12) : reciprocalOK (φ v) c r := by
  unfold reciprocalOK
  rw [inv_shift, sub_eq_add_neg c r,inv_shift,neg_sq,mul_neg,←sub_eq_add_neg,←add_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (paired_exp hr hz) (inv_pos.mpr (phi_pos _ _)).le

theorem flat_pair (ha : 0 < a) (c r : ℝ) : reciprocalOK (fun _ => a) c r := by
  unfold reciprocalOK credit
  linarith only [mul_nonneg (sq_nonneg r) (inv_pos.mpr ha).le]

theorem scaled_pair (ha : 0 < a) (hr : |r| ≤ 0.005) (hz : |c-v| ≤ 12) :
    reciprocalOK (fun y => a*φ v y) c r := by
  have h := gaussian_pair hr hz
  unfold reciprocalOK at h ⊢
  simp only [mul_inv_rev]
  linarith only [mul_le_mul_of_nonneg_right h (inv_pos.mpr ha).le]

def harmonic (D : ℝ → ℝ) (l v y : ℝ) := rate (φ v y) (D y) l
variable {D : ℝ → ℝ}
theorem harm_pos (hd : ∀ y, 0 < D y) (hl : 0 ≤ l) (v y : ℝ) :
    0 < harmonic D l v y :=
  div_pos (mul_pos (phi_pos ..) (hd _))
    (add_pos_of_pos_of_nonneg (hd _) (mul_nonneg hl (phi_pos ..).le))

theorem reciprocal (hd : ∀ y, 0 < D y) (l v y : ℝ) :
    (harmonic D l v y)⁻¹ = (φ v y)⁻¹ + l * (D y)⁻¹ := by
  have hp := phi_pos v y
  have hu := hd y
  rw [harmonic,rate,inv_div]
  field_simp

theorem pair_cost {u w m f : ℝ} (hu : 0 < u) (hw : 0 < w) (hm : 0 < m)
    (h : f * (u⁻¹+w⁻¹) ≤ 2 * m⁻¹) : 2*m*f ≤ u+w := by
  field_simp at h
  apply le_of_mul_le_mul_right _ (add_pos hu hw)
  linarith only [h,sq_nonneg (u-w)]

theorem lower_pair (hr : |r| ≤ 0.005) (hz : |c-v| ≤ 12) (hl : 0 ≤ l)
    (hd : ∀ y, 0 < D y) (hp : reciprocalOK D c r) :
    2 * harmonic D l v c * credit r ≤ harmonic D l v (c+r)+harmonic D l v (c-r) := by
  refine pair_cost (harm_pos hd hl _ _) (harm_pos hd hl _ _) (harm_pos hd hl _ _)
    ?_
  simp only [reciprocal hd]
  have hv := gaussian_pair hr hz
  unfold reciprocalOK at hv hp
  linarith only [hv,mul_le_mul_of_nonneg_left hp hl]
end Wits.Gaussian.V14.RayProof.Midpoint
