/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeMatrixShift

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Packet
namespace Signal
variable {g l v w M h y : ℝ}

def pointSlope (g l v b y : ℝ) :=
  tangent (φ v y) g l * ((y-v)*φ v y) * (max 0 (v-b))^2 +
    2 * rate (φ v y) g l * max 0 (v-b)

theorem point_upper {b : ℝ} (hg : 0 < g) (hl : 0 ≤ l)
    (hm : max 0 (v-b) ≤ M) (h y : ℝ) :
    rate (φ (v+h) y) g l * (max 0 (v+h-b))^2 ≤
      rate (φ v y) g l * (max 0 (v-b))^2 + h*pointSlope g l v b y + remainder M v h y := by
  let d := max 0 (v-b)
  let p := φ v y
  let q := φ (v+h) y
  let a := rate p g l
  let c := rate q g l
  let r := tangent p g l
  have hd : 0 ≤ d := le_max_left _ _
  have hp : 0 < p := phi_pos _ _
  have hq : 0 < q := phi_pos _ _
  obtain ⟨_,_,hr,hs,he,ht⟩ := fraction hp hq hg hl
  obtain ⟨hc,hc',_⟩ := fraction hq hp hg hl
  have hu : c-a ≤ r*(h*((y-v)*p)) + spread v h y := by
    apply ht.trans
    have h₁ := mul_nonneg hr (mul_nonneg (sq_nonneg h) hp.le)
    have h₂ := mul_le_of_le_one_left (spread_pos v h y) hs
    change r * (q-p) ≤ _
    change r ≤ 1 at hs
    change r * spread v h y ≤ _ at h₂
    unfold spread at h₂ ⊢
    dsimp [p,q] at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  have h₁ := mul_le_mul_of_nonneg_right hu (sq_nonneg d)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hm 2) (spread_pos v h y)
  have h₃ : 2*(c-a)*d*h ≤ 2*M*|h| *changeLimit v h y := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hd,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h₃ : |c-a| ≤ changeLimit v h y := he.trans (change_bound ..)
    have h₄ := mul_le_mul h₃ hm hd ((abs_nonneg _).trans h₃)
    linarith only [mul_le_mul_of_nonneg_right h₄ (abs_nonneg h)]
  have h₄ : c*h^2 ≤ q*h^2 := mul_le_mul_of_nonneg_right hc' (sq_nonneg h)
  have h₅ : c*(max 0 (v+h-b))^2 ≤ c*(d^2+2*d*h+h^2) := by
    rw [show v+h-b=v-b+h by ring]
    exact mul_le_mul_of_nonneg_left (hinge _ _) hc
  change c*(max 0 (v+h-b))^2 ≤ a*d^2+h*(r*((y-v)*p)*d^2+2*a*d)+
    (M^2*spread v h y+2*M*|h| *changeLimit v h y+h^2*q)
  linarith only [h₁,h₂,h₃,h₄,h₅]
end Signal
end Wits.Gaussian.V14.RayProof
