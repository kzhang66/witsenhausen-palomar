/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracWayHeight
public import WitsBenchmark.PracFarGrid_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

open Central
set_option backward.isDefEq.respectTransparency false in
theorem source_integral {F : ℝ → ℝ} (hi : Integrable F p.source) :
    Integrable (fun x => dens p x * F x) ∧
    (∫ x, F x ∂p.source) = ∫ x, dens p x * F x := by
  rw [source,integral_gaussianReal_eq_integral_smul p.Vpos]
  rw [source,gaussianReal_of_var_ne_zero _ p.Vpos,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  simp only [gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg ..),smul_eq_mul] at hi
  exact ⟨hi,rfl⟩

theorem source_slide (hp : p.σ=5) (x t : ℝ) :
    dens p (t+x) = exp (-(2*t*x+t^2)/50)*dens p x := by
  rw [Numbers.source_density hp,Numbers.source_density hp]
  have he : exp ((t+x)^2/50)*exp (-(2*t*x+t^2)/50) = exp (x^2/50) := by
    rw [← Real.exp_add]
    congr 1
    ring
  field_simp
  rw [← he]
  ring_nf

theorem signed_shift {F G : ℝ → ℝ} (hp : p.σ=5) (ht : 0 ≤ t)
    (hi : Integrable F p.source) (hj : Integrable G p.source)
    (h1 : ∀ x, F (t+x) ≤ G x)
    (h2 : ∀ x ≤ a, G x ≤ 0) (h3 : ∀ x, a < x → 0 ≤ G x)
    (hg : (∫ x, G x ∂p.source) ≤ 0) : (∫ x, F x ∂p.source) ≤ 0 := by
  obtain ⟨hu,he⟩ := source_integral hi
  obtain ⟨hv,hf⟩ := source_integral hj
  have hw : Integrable (fun x => dens p (t+x)*F (t+x)) :=
    ((measurePreserving_add_left volume t).integrable_comp hu.aestronglyMeasurable).mpr hu
  let w := fun x => exp (-(2*t*x+t^2)/50)
  have hm : Antitone w := by
    intro x y h
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h ht])
  rw [hf] at hg
  rw [he,← integral_add_left_eq_self _ t]
  have hx : (∫ x, w a*(dens p x*G x)) ≤ 0 := by
    rw [integral_const_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hg
  apply le_trans (integral_mono hw (hv.const_mul (w a)) _) hx
  intro x
  have hd : 0 ≤ dens p x := gaussianPDFReal_nonneg ..
  apply le_trans (mul_le_mul_of_nonneg_left (h1 x) (show 0 ≤ dens p (t+x) from gaussianPDFReal_nonneg ..))
  rw [source_slide hp,mul_assoc]
  rcases le_or_gt x a with h|h
  · exact mul_le_mul_of_nonpos_right (hm h) (mul_nonpos_of_nonneg_of_nonpos hd (h2 x h))
  exact mul_le_mul_of_nonneg_right (hm h.le) (mul_nonneg hd (h3 x h))

end Wits.Gaussian.Local.Low
