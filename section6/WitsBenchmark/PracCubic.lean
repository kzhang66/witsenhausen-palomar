/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBand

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

theorem var_formula (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    deriv (post μ) = fun y => Q μ y/Z μ y - (post μ y)^2 := by
  funext y
  rw [(posterior_variance μ y).deriv,loss_eq]
  have := Zpos μ y
  unfold post
  field_simp
  ring

theorem Band.post_second (hs : Band μ w b) (y : ℝ) :
    HasDerivAt (deriv (post μ))
      (third μ y/Z μ y-3*post μ y*(Q μ y/Z μ y)+2*(post μ y)^3) y := by
  have hz := Zpos μ y
  rw [var_formula]
  convert ((hs.q_deriv y).div (Zderiv μ y) hz.ne').sub ((posterior_variance μ y).pow 2) using 1
  rw [loss_eq]
  unfold post
  grind

theorem Band.raw_stats (hs : Band μ w b) (y : ℝ) :
    M μ y = Z μ y*post μ y ∧
    Q μ y = Z μ y*(deriv (post μ) y + post μ y^2) ∧
    third μ y = Z μ y*(deriv (deriv (post μ)) y+3*post μ y*deriv (post μ) y+post μ y^3) := by
  have hz := Zpos μ y
  rw [(hs.post_second y).deriv,var_formula]
  refine ⟨by unfold post;field_simp,?_,?_⟩ <;> field_simp <;> ring

def moments (a b c d u : ℝ) := a*u^3+b*u^2+c*u+d

theorem Band.raw_poly (hs : Band μ w b) (y A B C E : ℝ) :
    let f := fun u => moments A B C E u*W y u
    Integrable f μ ∧ (∫ u, f u ∂μ) = A*third μ y+B*Q μ y+C*M μ y+E*Z μ y := by
  have h1 := (hs.third_int y).const_mul A
  have h2 := (Qint μ y).const_mul B
  have h3 := (Mint μ y).const_mul C
  have h4 := (Zint μ y).const_mul E
  have he : (fun u => moments A B C E u*W y u) = (fun u =>
      A*(u^3*W y u)+B*(u^2*W y u)+C*(u*W y u)+E*W y u) := by
    funext u;unfold moments;ring
  dsimp only
  rw [he]
  refine ⟨((h1.add h2).add h3).add h4,?_⟩
  erw [integral_add ((h1.add h2).add h3) h4,integral_add (h1.add h2) h3,integral_add h1 h2,
       integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul]
  rfl

theorem Band.cubic (hs : Band μ w b) (y A B C E : ℝ)
    (ha : ∀ᵐ u ∂μ, 0 ≤ moments A B C E (u-post μ y)) :
    0 ≤ A*deriv (deriv (post μ)) y+B*deriv (post μ) y+E := by
  let p := post μ y
  have he (u : ℝ) : moments A B C E (u-p) =
      moments A (B-3*A*p) (3*A*p^2-2*B*p+C) (-A*p^3+B*p^2-C*p+E) u := by
    unfold moments;ring
  have hi : 0 ≤ (∫ u, moments A B C E (u-p)*W y u ∂μ) := by
    apply integral_nonneg_of_ae
    filter_upwards [ha] with u hu using mul_nonneg hu (Wpos y u).le
  simp_rw [he] at hi
  rw [(hs.raw_poly y _ _ _ _).2] at hi
  obtain ⟨h1,h2,h3⟩ := hs.raw_stats y
  rw [h1,h2,h3] at hi
  unfold p at hi
  apply nonneg_of_mul_nonneg_right _ (Zpos μ y)
  linarith only [hi]

end Wits.Gaussian.Local.Scatter
