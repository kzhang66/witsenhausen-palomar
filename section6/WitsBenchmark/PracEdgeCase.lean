/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracCrossSite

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

variable {i j l r : ℤ}

theorem GEdge.packed (e : GEdge h a z i j l r) (hu : l+r = j-i-1) : |l-r| ≤ 26 := by
  obtain ⟨x,hx,_,hd⟩ := e.crossing hu
  have hi := abs_lt.mp e.one
  have hj := abs_lt.mp e.two
  have hm := abs_lt.mp hd
  have he : site (j-r) = site (i+l)+0.04 := by
    rw [show j-r = i+l+1 by omega,site,site,Int.cast_add,Int.cast_one];ring
  have hs : site (l-r) = site (i+l)+site (j-r)-site i-site j := by
    unfold site;push_cast;ring
  have hf : |site (l-r)| < 0.04*27 := by
    rw [hs,abs_lt]
    constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2,hm.1,hm.2,hx.1,hx.2,he]
  rw [site,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.04),← Int.cast_abs] at hf
  have ht : (↑|l-r|:ℝ) < 27 := by linarith only [hf]
  have ht' : |l-r| < 27 := by exact_mod_cast ht
  omega

theorem GEdge.short_cases (e : GEdge h a z i j l r) (hij : j-i < 200) :
    l+r ≤ j-i-1 ∧ ((l+r = j-i-1 ∧ |l-r| ≤ 31) ∨
      (l+r < j-i-1 ∧ 65 ≤ l ∧ 65 ≤ r ∧
      ∀ d : ℤ, i+l < d → d < j-r → betweenCost h a z (site d) = 0.45)) := by
  refine ⟨e.separate,?_⟩
  rcases e.separate.eq_or_lt with hu|hu
  · exact .inl ⟨hu,(e.packed hu).trans (by decide)⟩
  obtain ⟨h1,h2⟩ := e.missing_counts hij hu
  exact .inr ⟨hu,h1,h2,fun _ hl hr => (e.missing hij hl hr).1⟩

end Wits.Gaussian.Local.Sites
