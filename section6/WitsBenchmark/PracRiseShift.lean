/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRiseTravel

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Rise
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters Trace
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

open Central
def kernel (a s : ℝ) := exp (-(s*(2*a+s))/50)

def factor (p : Parameters) (r a y : ℝ) := dens p r * exp (-(r-a)*y/25)

theorem factor_nonneg (p : Parameters) (r a y : ℝ) : 0 ≤ factor p r a y :=
  mul_nonneg (gaussianPDFReal_nonneg ..) (Real.exp_pos _).le

theorem factor_drop (ha : a ≤ r) (hs : s ≤ t) :
    factor p r a t ≤ factor p r a s := by
  unfold factor
  apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg ..)
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ha)])

theorem kernel_pos (a s : ℝ) : 0 < kernel a s := Real.exp_pos _

theorem kernel_drop (ha : 0 ≤ a) (hs : 0 ≤ s) (ht : s ≤ t) :
    kernel a t ≤ kernel a s := by
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right ht ha, pow_le_pow_left₀ hs ht 2])

theorem density_factor (hp : p.σ=5) (a r s : ℝ) :
    dens p (r+s) = factor p r a s * kernel a s := by
  rw [add_comm r,source_slide hp,factor,kernel,mul_comm _ (dens p r),mul_assoc (dens p r),← Real.exp_add]
  congr 2
  ring

theorem use_cover (hp : p.σ=5) (ha : a ≤ r) (hk : 0 < K) (hc : 0.06 ≤ c) (hs : s ≤ t)
    (hv : allowed K L J s v) (hb : cover K L J z c t b) :
    dens p (r+s) * heightScore c z v ≤ factor p r a (cut K L J c) * (kernel a s*b) := by
  have h1 : heightScore c z v ≤ b := by
    apply hb
    refine ⟨hv.1,?_⟩
    rcases hv.2 with h|h|h
    · exact .inl (h.trans (max_le_max le_rfl (div_le_div_of_nonneg_right hs hk.le)))
    · exact .inr (.inl ⟨h.1.trans hs,h.2⟩)
    exact .inr (.inr (h.trans hs))
  have h2 := (kernel_pos a s).le
  rw [density_factor hp a,mul_assoc]
  rcases lt_or_ge s (cut K L J c) with h|h
  · exact le_trans (mul_le_mul_of_nonpos_right (factor_drop ha h.le)
      (mul_nonpos_of_nonneg_of_nonpos h2 (before_cut hk hc h hv)))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h2) (factor_nonneg ..))
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h2) (factor_nonneg ..))
    (mul_le_mul_of_nonneg_right (factor_drop ha h)
      (mul_nonneg h2 (cover_nonneg hk (by linarith only [hc]) (h.trans hs) hb)))

end Wits.Gaussian.Local.Low.Rise
