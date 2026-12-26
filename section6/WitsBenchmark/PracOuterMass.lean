/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracMass_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Scatter
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}

structure Side where
  dist : ℝ
  ratio : ℝ
  back : ℝ
  far : 4.2 ≤ dist
  mass : 0 ≤ ratio
  nonneg : 0 ≤ back

def Far (σ : Measure ℝ) (e : ℝ) (s : Side) := ∀ᵐ u ∂σ, s.dist ≤ e*u

def distance (σ : Measure ℝ) (e z t : ℝ) := e*(M σ z-t*Z σ z)
def pull (μ ν σ : Measure ℝ) (m e z : ℝ) :=
  m*distance σ e z (post ν z)/Z μ z

theorem distance_id (σ : Measure ℝ) [IsProbabilityMeasure σ] (e z t : ℝ) :
    distance σ e z t = ∫ u, (e*(u-t))*W z u ∂σ := by
  have he : (fun u => (e*(u-t))*W z u) = (fun u => e*(u*W z u-t*W z u)) := by
    ext;ring
  rw [he,integral_const_mul,integral_sub (Mint σ z) ((Zint σ z).const_mul t),integral_const_mul]
  rfl

theorem distance_int (σ : Measure ℝ) [IsProbabilityMeasure σ] (e z t : ℝ) :
    Integrable (fun u => (e*(u-t))*W z u) σ := by
  have he : (fun u => (e*(u-t))*W z u) = (fun u => e*(u*W z u-t*W z u)) := by
    ext;ring
  rw [he]
  exact ((Mint σ z).sub ((Zint σ z).const_mul t)).const_mul e

variable {s : Side}

theorem Far.lo (he : Far σ e s) (z t : ℝ) :
    (s.dist-e*t)*Z σ z ≤ distance σ e z t := by
  rw [distance_id,Z,← integral_const_mul]
  apply integral_mono_ae ((Zint σ z).const_mul _) (distance_int σ e z t)
  filter_upwards [he] with u hu
  exact mul_le_mul_of_nonneg_right (by linarith) (Wpos z u).le

theorem Far.dist_nn (he : Far σ e s) (hs : Band ν w b) (h1 : |e|=1) (z : ℝ) :
    0 ≤ distance σ e z (post ν z) := by
  have h2 := le_abs_self (e*post ν z)
  rw [abs_mul,h1,one_mul] at h2
  exact le_trans (mul_nonneg (by linarith [s.far,hs.abs_mean z,hs.cap]) (Zpos σ z).le)
    (he.lo _ _)

theorem Far.squared (he : Far σ e s) (h1 : |e|=1) (hs : Band ν w b) (z : ℝ) :
    (s.dist-e*post ν z)*distance σ e z (post ν z) ≤ loss σ z (post ν z) := by
  rw [distance_id,← integral_const_mul]
  apply integral_mono_ae ((distance_int _ _ _ _).const_mul _) (loss_int _ _ _)
  filter_upwards [he] with u hu
  have h2 := le_abs_self (e*post ν z)
  rw [abs_mul,h1,one_mul] at h2
  have h3 : s.dist-e*post ν z ≤ e*(u-post ν z) := by linarith
  have h4 : 0 ≤ s.dist-e*post ν z := by linarith [s.far,hs.abs_mean z,hs.cap]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Wpos _ _).le
  refine le_trans (mul_le_mul_of_nonneg_right h3 (h4.trans h3)) (le_of_eq ?_)
  rw [← sq,mul_pow,← sq_abs e,h1,one_pow,one_mul]

theorem Far.debit (he : Far σ e s) (h1 : |e|=1) (hs : Band ν w b) (z : ℝ) :
    (s.dist-e*post ν z-w^2/(s.dist-2*w))*distance σ e z (post ν z) ≤
      loss σ z (post ν z)-deriv (post ν) z*Z σ z := by
  have h0 := le_abs_self (e*post ν z)
  rw [abs_mul,h1,one_mul] at h0
  have hp : 0 < s.dist-2*w := by linarith [s.far,hs.cap]
  have hl : (s.dist-2*w)*Z σ z ≤ distance σ e z (post ν z) :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [hs.abs_mean z]) (Zpos σ z).le)
      (he.lo _ _)
  have ht := mul_le_mul_of_nonneg_left hl (div_nonneg (sq_nonneg w) hp.le)
  rw [← mul_assoc,div_mul_cancel₀ _ hp.ne'] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right (hs.var_bounds z).2.2 (Zpos σ z).le,
    he.squared h1 hs z]

end Wits.Gaussian.Local.Scatter
