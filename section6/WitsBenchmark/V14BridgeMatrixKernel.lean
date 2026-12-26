/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeMatrixGroups

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Packet
variable {p H D B : ℝ → ℝ} {L' : ℝ} {s : Bool}
def proxy (s : Bool) (D B : ℝ → ℝ) (L v y : ℝ) :=
  φ v y * D y / (D y + L * φ v y) * (max 0 (signed s (fun _ => v) y - B y))^2

theorem compare_rate {f p d l u : ℝ} (hf : 0 < f) (hp : 0 < p) (hd : 0 ≤ d)
    (hdp : d ≤ p) (hl : 0 < l) (hu : l ≤ u) :
    f*d/(d+u*f) ≤ f*p/(p+l*f) := by
  rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos hd (mul_pos (hl.trans_le hu) hf))
    (add_pos hp (mul_pos hl hf))]
  have h := mul_le_mul hdp hu hl.le hp.le
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg f)]

theorem clip {a b c : ℝ} (h : b ≤ c) :
    (max 0 (a-c))^2 ≤ (a-b)^2 := by
  rw [←sq_abs (a-b)]
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le (abs_nonneg _)
    ((sub_le_sub_left h _).trans (le_abs_self _))) _

theorem proxy_le {y v : ℝ} (hp : 0 < p y) (hd : 0 ≤ D y)
    (hdp : D y ≤ p y) (hH : signed s H y ≤ B y)
    (hl : 0 < L) (hl' : L ≤ L') :
    proxy s D B L' v y ≤ charge p H L v y := by
  have h : (max 0 (signed s (fun _ => v) y - B y))^2 ≤ (v-H y)^2 := by
    cases s
    · change -H y ≤ B y at hH
      change (max 0 (-v - B y))^2 ≤ _
      simpa only [neg_sub_neg,sub_sq_comm (H y) v] using clip (a:=-v) hH
    · exact clip (a:=v) hH
  have h0 := phi_pos v y
  exact mul_le_mul (compare_rate h0 hp hd hdp hl hl') h (sq_nonneg _)
    (div_nonneg (mul_nonneg h0.le hp.le) (add_pos hp (mul_pos hl h0)).le)

theorem proxy_nonneg {y v : ℝ} (hd : 0 ≤ D y) (hl : 0 < L) :
    0 ≤ proxy s D B L v y :=
  mul_nonneg (div_nonneg (mul_nonneg (phi_pos _ _).le hd)
    (add_nonneg hd (mul_pos hl (phi_pos _ _)).le)) (sq_nonneg _)
end Wits.Gaussian.V14.RayProof
