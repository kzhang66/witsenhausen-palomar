/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Wits.RemoteIrregular
public import Wits.I94

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase
open Parameters Reference Trace
set_option maxHeartbeats 3000000
set_option autoImplicit false
variable {p : Parameters} {T S h : ℝ → ℝ} {r g : ℝ}

/-- A quantitative jump witnessed on both sides, after any changes on null sets. -/
def EssentialJump (S : ℝ → ℝ) (r g : ℝ) : Prop :=
  ¬ ContinuousAt S r ∧
  ∀ l u : ℝ, l < r → r < u →
    ∃ x ∈ Ioo l r, ∃ y ∈ Ioo r u, g < S y - S x

theorem transfer_jump (ht : T ∈ p.canonical) (he : S =ᵐ[p.source] T)
    (hg : 0 ≤ g) (hj : g < T r - leftSignal T r) : EssentialJump S r g := by
  constructor
  · intro hc
    rw [Remote.contact_at_continuity ht he hc, sub_self] at hj
    exact (not_lt.mpr hg) hj
  intro l u hl hu
  have ha (a b : ℝ) (hab : a < b) : ∃ x ∈ Ioo a b, S x = T x := by
    by_contra hn
    have hzero : p.source (Ioo a b) = 0 := measure_mono_null
      (show Ioo a b ⊆ {x | ¬ S x = T x} from fun x hx heq => hn ⟨x,hx,heq⟩)
      (ae_iff.mp he)
    have hv := gaussianReal_absolutelyContinuous' 0 p.Vpos hzero
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hv
    exact (not_le.mpr (sub_pos.mpr hab)) hv
  obtain ⟨x,hx,hxe⟩ := ha _ _ hl
  obtain ⟨y,hy,hye⟩ := ha _ _ hu
  have hm := mono_choice p.Kpos (Remote.canonical_policy ht).opt
  have hb : BddAbove (T '' Iio r) := ⟨T r,by rintro _ ⟨z,hz,rfl⟩; exact hm (le_of_lt hz)⟩
  have hxl : T x ≤ leftSignal T r := le_csSup hb (mem_image_of_mem T hx.2)
  refine ⟨x,hx,y,hy,?_⟩
  rw [hxe,hye]
  exact hj.trans_le (sub_le_sub (hm hy.1.le) hxl)

/-- Every optimum has arbitrarily remote quantitative jumps on both tails.
Only admissibility and exact optimality are supplied. -/
theorem optimal_tails (ha : Admissible classical.source S h)
    (ho : classical.cost S h = classical.optimum) :
    ∃ T ∈ classical.canonical, S =ᵐ[classical.source] T ∧
      ∀ᶠ s : ℝ in atTop,
        (∃ r ∈ Ioo s (2*s), 0.043*|r| < T r-leftSignal T r ∧
          EssentialJump S r (0.043*|r|)) ∧
        (∃ r ∈ Ioo (-2*s) (-s), 0.043*|r| < T r-leftSignal T r ∧
          EssentialJump S r (0.043*|r|)) := by
  obtain ⟨w,hw,he⟩ := classical.exact_optimal_rep ha ho
  have ht := (classical.in_canonical hw).1
  refine ⟨_,ht,he.1,?_⟩
  filter_upwards [Remote.theorem_3_2 (by norm_num [classical]) (by norm_num [classical]) ht] with s hpair
  rw [show 1.075/classical.σ^2 = (0.043:ℝ) by norm_num [classical]] at hpair
  obtain ⟨⟨x,hx,hxl⟩,⟨y,hy,hyl⟩⟩ := hpair
  exact ⟨⟨x,hx,hxl,transfer_jump ht he.1 (by positivity) hxl⟩,
     ⟨y,hy,hyl,transfer_jump ht he.1 (by positivity) hyl⟩⟩

end Wits.Gaussian.V14.Staircase
