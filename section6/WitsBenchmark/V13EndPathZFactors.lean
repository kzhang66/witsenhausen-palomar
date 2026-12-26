/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathZMotion

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


def sourceW (t : Fin 14 → ℝ) (i : Fin 13) (z : ℝ) :=
  spanW t i/2*(unitFactor/5*sourceShape (pointW t i z))

theorem exponent_motion {a b : ℝ} (ha : |a| ≤ 49.4) (hb : |b-a| ≤ 0.00200011) :
    |-(b^2/50)- -(a^2/50)| ≤ 50*0.00200011/25 := by
  have hh : |b+a| ≤ 100 := by
    rw [show b+a = (b-a)+(a+a) by ring]
    exact (abs_add_le _ _).trans ((add_le_add hb ((abs_add_le a a).trans
      (add_le_add ha ha))).trans (by norm_num))
  rw [show -(b^2/50)- -(a^2/50) = -((b-a)*(b+a))/50 by ring,abs_div,abs_neg,abs_mul]
  norm_num
  linarith only [mul_le_mul hb hh (abs_nonneg _) (by norm_num)]

theorem ratio_numeric {a b d : ℝ} (ha : 6.58 < a) (hb : |b-a| ≤ 2*0.00200011)
    (hd : |d| ≤ 50*0.00200011/25) :
    0.9953 < b/a*Real.exp d ∧ b/a*Real.exp d < 1.0047 := by
  have hp : (0:ℝ) < a := by linarith
  have hl : 1-2*0.00200011/6.58 ≤ b/a := by
    rw [le_div_iff₀ hp];linarith [(abs_le.mp hb).1]
  have hu : b/a ≤ 1+2*0.00200011/6.58 := by
    rw [div_le_iff₀ hp];linarith [(abs_le.mp hb).2]
  have hx : 1-50*0.00200011/25 ≤ Real.exp d := by
    linarith [(abs_le.mp hd).1,Real.add_one_le_exp d]
  have hy : Real.exp d ≤ 1/(1-50*0.00200011/25) :=
    (Real.exp_le_exp.mpr (abs_le.mp hd).2).trans
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
  exact ⟨lt_of_lt_of_le (by norm_num) (mul_le_mul hl hx (by norm_num)
    (le_trans (by norm_num) hl)),
    lt_of_le_of_lt (mul_le_mul hu hy (Real.exp_pos d).le (by norm_num)) (by norm_num)⟩

theorem exact_factor {t : Fin 14 → ℝ} (i : Fin 13) (z : ℝ) :
    sourceW t i z/sourceW cutRef i z = spanW t i/spanW cutRef i *
      Real.exp (-(pointW t i z^2/50)- -(pointW cutRef i z^2/50)) := by
  have hp := norm_pos
  have hl : 0 < spanW cutRef i := (by norm_num : (0:ℝ)<6.581).trans_le (width_center i).1
  unfold sourceW sourceShape
  rw [Real.exp_sub]
  field_simp

theorem source_ratio (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    {z : ℝ} (hz : |z| ≤ 1) (i : Fin 13) :
    0.9953 < sourceW (displaced θ v) i z/sourceW cutRef i z ∧
    sourceW (displaced θ v) i z/sourceW cutRef i z < 1.0047 := by
  obtain ⟨h₁,h₂⟩ := lifted_motion ht hv hz i
  rw [exact_factor]
  exact ratio_numeric (lt_of_lt_of_le (by norm_num : (6.58:ℝ)<6.581)
    (width_center i).1) h₂ (exponent_motion (point_radius hz i) h₁)

end Wits.Gaussian.V13.FixedPath
