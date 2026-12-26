/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRiseShift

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
def integrand (p : Parameters) (T : ℝ → ℝ) (r z c s : ℝ) :=
  dens p (r+s)*heightScore c z (T (r+s)-T r)

theorem average (ht : T ∈ p.canonical) (r z c : ℝ) :
    Integrable (integrand p T r z c) ∧
    (∫ s in Ioi (0:ℝ), integrand p T r z c s) =
      ∫ x in Ioi r, heightScore c z (T x-T r) ∂p.source := by
  let F := fun x => heightScore c z (T x-T r)
  have h := (source_integral (p:=p) (score_int ht.1.sig (T r) z c)).1
  constructor
  · exact ((measurePreserving_add_left volume r).integrable_comp h.aestronglyMeasurable).mpr h
  symm
  rw [← integral_indicator measurableSet_Ioi,source,integral_gaussianReal_eq_integral_smul p.Vpos,
    ← integral_add_left_eq_self _ r,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with s
  have he : r+s ∈ Ioi r ↔ s ∈ Ioi (0:ℝ) := by simp
  simp only [indicator,he,smul_eq_mul,dens,integrand]
  split <;> simp

theorem height (ht : T ∈ p.canonical) (hc : 0 ≤ c)
    (h : (∫ s in Ioi (0:ℝ), integrand p T r z c s) ≤ 0) :
    p.fit T (T r+z)-T r ≤ c := by
  rw [(average ht r z c).2] at h
  apply eq_S4_6 ht hc (r:=r) (fun _ hx => mono_choice p.Kpos (Remote.canonical_policy ht).opt hx.le)
  rw [ProbabilityTheory.cond,integral_smul_measure,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg h

def tail (s x : ℝ) := exp ((-0.5)*(x-s))

theorem end_integral (s : ℝ) : Integrable (tail s) (volume.restrict (Ioi s)) ∧
    (∫ x in Ioi s, tail s x) = 2 := by
  have h : (∫ x in Ioi s, tail s x) = 2 := by
    rw [← integral_indicator measurableSet_Ioi,← integral_add_right_eq_self _ s]
    have he : (fun x : ℝ => (Ioi s).indicator (tail s) (x+s)) =
        (Ioi 0).indicator (fun x => exp ((-0.5)*x)) := by
      funext x
      have hh : x+s ∈ Ioi s ↔ x ∈ Ioi (0:ℝ) := by simp
      simp only [indicator,hh,tail,add_sub_cancel_right]
    rw [he,integral_indicator measurableSet_Ioi,integral_exp_mul_Ioi (by norm_num)]
    norm_num
  refine ⟨?_,h⟩
  by_contra hn
  rw [integral_undef hn] at h
  norm_num at h

theorem kernel_end (ha : 12.5 ≤ a+s) (hx : s ≤ x) :
    kernel a x ≤ kernel a s * tail s x := by
  rw [kernel,kernel,tail,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hx),sq_nonneg (x-s)]

end Wits.Gaussian.Local.Low.Rise
