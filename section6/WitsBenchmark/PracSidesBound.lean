/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracDefect_M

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

variable {s p q : Side}

theorem Far.cap (he : Far σ e s) (h1 : |e|=1) (hs : Band ν w b)
    (ha : 0.034 ≤ a) (_hm : 0 ≤ m) (hu : m ≤ s.ratio*a)
    (hz : a*Z ν z ≤ Z μ z) :
    pull μ ν σ m e z ≤ (max s.dist (e*z+1)+2*w)*s.ratio*
      exp (((|z|+2*w)^2-(max (s.dist-e*z) 0)^2)/2) := by
  have h0 : 0 ≤ a := by linarith
  have hW := (mul_le_mul_of_nonneg_left (hs.lower z) h0).trans hz
  have hd : 0 ≤ max s.dist (e*z+1)+2*w := by
    linarith only [le_max_left s.dist (e*z+1),s.far,hs.pos]
  have hr := s.mass
  have hh := mul_le_mul hu (he.kernel h1 hs z) (he.dist_nn hs h1 z) (by positivity)
  rw [pull,div_le_iff₀ (Zpos μ z)]
  refine le_trans hh (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hW (by positivity)))
  rw [mul_left_comm _ a,mul_assoc _ (exp _) (exp _),← Real.exp_add]
  ring_nf

theorem Far.enclose (he : Far σ e s) (h1 : |e|=1) (hs : Band ν w b)
    (ha : 0.034 ≤ a) (hm : 0 ≤ m) (hu : m ≤ s.ratio*a)
    (hz : a*Z ν z ≤ Z μ z) (hz' : m*Z σ z ≤ Z μ z) (hl : m*loss σ z z ≤ loss μ z z) :
    0 ≤ pull μ ν σ m e z ∧ (0 ≤ e*z → pull μ ν σ m e z ≤ L s w |z|) ∧
      (e*z ≤ 0 → pull μ ν σ m e z ≤ N s w |z|) := by
  have ht := he.cap h1 hs ha hm hu hz
  have hx : |e*z| = |z| := by rw [abs_mul,h1,one_mul]
  refine ⟨div_nonneg (mul_nonneg hm (he.dist_nn hs h1 z)) (Zpos _ _).le,?_,?_⟩
  · intro hy
    rw [abs_of_nonneg hy] at hx
    rw [hx] at ht
    exact le_min (linear_pull hs ha hz hm hl hz' h1) ht
  intro hy
  rw [abs_of_nonpos hy] at hx
  rw [max_eq_left (by linarith [s.far] : e*z+1 ≤ s.dist),
    max_eq_left (by linarith [s.far] : 0 ≤ s.dist-e*z),
    show s.dist-e*z=s.dist+|z| by linarith] at ht
  exact ht

theorem Population.enclose (h : Population μ ν σ τ a m n w b p q) (z : ℝ) :
    let P := pull μ ν σ m 1 z
    let Q := pull μ ν τ n (-1) z
    0 ≤ P ∧ 0 ≤ Q ∧
      (0 ≤ z → P ≤ L p w |z| ∧ Q ≤ N q w |z|) ∧
      (z ≤ 0 → Q ≤ L q w |z| ∧ P ≤ N p w |z|) := by
  obtain ⟨ha,hp,hq,hl,hr⟩ := h.mix.major z
  obtain ⟨h0,h1,h2⟩ := h.forward.enclose (by norm_num) h.inside h.mix.mass h.mix.pos h.massPos ha hp hl
  obtain ⟨h3,h4,h5⟩ := h.reverse.enclose (by norm_num) h.inside h.mix.mass h.mix.neg h.massNeg ha hq hr
  exact ⟨h0,h3,fun hz => ⟨h1 (by linarith),h5 (by linarith)⟩,
    fun hz => ⟨h4 (by linarith),h2 (by linarith)⟩⟩

end Wits.Gaussian.Local.Scatter
