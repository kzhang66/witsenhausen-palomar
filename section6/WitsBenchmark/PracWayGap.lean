/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracWayComplete
public import Wits.TraceCheck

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

open Trace
def EmptyGap (T : ℝ → ℝ) (u g : ℝ) := ∀ x, T x ≤ u-g ∨ u ≤ T x

theorem empty_of_jump (hm : Monotone T) (hj : g ≤ T r - leftSignal T r) :
    EmptyGap T (T r) g := by
  intro x
  rcases lt_or_ge x r with hx|hx
  · have h1 : BddAbove (T '' Iio r) :=
      ⟨T r,by rintro _ ⟨y,hy,rfl⟩; exact hm (le_of_lt hy)⟩
    have h2 : T x ≤ leftSignal T r := le_csSup h1 (mem_image_of_mem T hx)
    exact .inl (by linarith only [h2,hj])
  exact .inr (hm hx)

theorem gap_moments {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hg : 0 ≤ g) (hs : ∀ᵐ x ∂ν, x ≤ u-g ∨ u ≤ x) (y : ℝ) :
    0 ≤ deriv (post ν) y+(post ν y-u)*(post ν y-u+g) := by
  have he : 0 ≤ Q ν y+(g-2*u)*M ν y+(u^2-u*g)*Z ν y := by
    unfold Q M Z
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_add (Qint ν y) ((Mint ν y).const_mul (g-2*u)),
      ← integral_add (f:=fun a => a^2*W y a + (g-2*u)*(a*W y a)) ((Qint ν y).add ((Mint ν y).const_mul (g-2*u))) ((Zint ν y).const_mul _)]
    apply integral_nonneg_of_ae
    filter_upwards [hs] with x hx
    rw [show x^2*W y x+(g-2*u)*(x*W y x)+(u^2-u*g)*W y x =
      (x-u)*(x-u+g)*W y x by ring]
    apply mul_nonneg _ (Wpos _ _).le
    rcases hx with hx|hx
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    exact mul_nonneg (by linarith) (by linarith)
  have hz := Zpos ν y
  rw [(posterior_variance ν y).deriv,loss_eq,post]
  refine le_trans (div_nonneg he hz.le) (le_of_eq ?_)
  field_simp
  ring

theorem gap_ineq (ht : T ∈ p.canonical) (hg : 0 ≤ g) (hs : EmptyGap T u g) (z : ℝ) :
    let H := fun w => p.fit T (u+w)-u
    0 ≤ deriv H z+H z*(H z+g) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have h1 : ∀ᵐ x ∂p.source.map T, x ≤ u-g ∨ u ≤ x := by
    exact (ae_map_iff ht.1.sig.aemeasurable
      (measurableSet_le measurable_id measurable_const |>.union
        (measurableSet_le measurable_const measurable_id))).mpr (.of_forall hs)
  have h2 : HasDerivAt (fun w => p.fit T (u+w)-u) (deriv (p.fit T) (u+z)) z := by
    have h3 : DifferentiableAt ℝ (p.fit T) (u+z) :=
      (posterior_variance _ _).differentiableAt
    simpa using (h3.hasDerivAt.comp z ((hasDerivAt_id' z).const_add u)).sub_const u
  dsimp only
  rw [h2.deriv]
  exact gap_moments hg h1 _

end Wits.Gaussian.Local.Low
