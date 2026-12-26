/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracAcross_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

def splitLaw (p : Parameters) := gaussianReal 0 (⟨p.σ^2/2,by positivity⟩ : ℝ≥0)
instance splitLaw_one (p : Parameters) : IsProbabilityMeasure (splitLaw p) := by
  have h : ∀ (m : ℝ) (v : ℝ≥0), IsProbabilityMeasure (gaussianReal m v) := fun _ _ => inferInstance
  exact h _ _

theorem difference (p : Parameters) :
    ((splitLaw p).prod (splitLaw p)).map (fun z : ℝ × ℝ => z.1-z.2) = p.source := by
  apply Measure.ext_of_charFun
  funext t
  let f := fun x : ℝ => Complex.exp ((t:ℂ)*(x:ℂ)*Complex.I)
  have hf : Continuous f := by unfold f;fun_prop
  have he : charFun (Measure.map (fun z : ℝ × ℝ => z.1-z.2) ((splitLaw p).prod (splitLaw p))) t =
      charFun (splitLaw p) t * charFun (splitLaw p) (-t) := by
    rw [charFun_apply_real,charFun_apply_real,charFun_apply_real,
      integral_map (by fun_prop) hf.aestronglyMeasurable,← integral_prod_mul]
    apply integral_congr_ae
    refine .of_forall fun z => ?_
    dsimp only [f]
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have hg : ∀ (m v s : ℝ) (h : 0 ≤ v), charFun (gaussianReal m (⟨v,h⟩ : ℝ≥0)) s =
      Complex.exp ((s:ℂ)*(m:ℂ)*Complex.I-(v:ℂ)*(s:ℂ)^2/2) := fun m v s h => charFun_gaussianReal s
  rw [he]
  refine (congrArg₂ (fun a b : ℂ => a*b) (hg _ _ _ _) (hg _ _ _ _)).trans (Eq.trans ?_ (hg _ _ _ _).symm)
  show Complex.exp _ * Complex.exp _ = _
  rw [← Complex.exp_add]
  push_cast
  ring_nf

end Wits.Gaussian.Local.Sites
