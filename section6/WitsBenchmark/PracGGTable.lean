/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracGGCell

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Charge
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Packet TableBound
variable {u c s : ℝ} {p : Parameters}

variable {N : ℕ} {A B : ℕ → ℝ}
def Supports (N : ℕ) (a b g m n : ℝ) (A B : ℕ → ℝ) : Prop :=
  ∀ i, i < N → ∃ F G : Leg a b g m n (point N i) (point N (i+1)),
    A i ≤ F.exactBill a ∧ B i ≤ G.exactBill b

theorem gg_table (hc : Continuous h) (hD : 0 ≤ D) (hh : ∀ y, |h y| ≤ 2*|y|+D)
    (ha : 0 < a) (hb : b=a+0.04) (hw : w ∈ Icc (0:ℝ) 1)
    (he : g=(1-w)*a+w*b) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hN : 0 < N) (ht : Supports N a b g m n A B) (z : ℝ) :
    (1-w)*(∑ i ∈ Finset.range N, A i)+w*(∑ i ∈ Finset.range N, B i) ≤
      m*rightPart h z+n*leftPart h (z+g) := by
  have hg : 0 < g := by
    linarith only [he,ha,mul_nonneg hw.1 (by linarith only [hb] : 0 ≤ b-a)]
  obtain ⟨hi,hf⟩ := restricted hc hD hh hg hm hn z false
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine le_trans (mesh_sum hN hi _ ?_) hf
  intro i h1 h2
  obtain ⟨F,G,h3,h4⟩ := ht i h1
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hw.2))
    (mul_le_mul_of_nonneg_left h4 hw.1))
    (leg_blend ha hb hw he (cell_bounds h1).2.1 hm hn F G h2)

open Sites

def knot0 (g : ℝ) := (0.04:ℝ)*⌊g/0.04⌋
def fraction (g : ℝ) := Int.fract (g/0.04)
theorem between_knots (g : ℝ) :
    fraction g ∈ Icc (0:ℝ) 1 ∧ g = (1-fraction g)*knot0 g+fraction g*(knot0 g+0.04) := by
  refine ⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,?_⟩
  unfold fraction knot0 Int.fract;ring

theorem gap_test (z g : ℝ) (F : ℝ → ℝ) :
    Integrable (fun t => F (move (z+g) t-move z t)) uniform ∧
    (∫ t, F (move (z+g) t-move z t) ∂uniform) =
      (1-fraction g)*F (knot0 g)+fraction g*F (knot0 g+0.04) := by
  let A := F (knot0 g)
  let B := (F (knot0 g+0.04)-A)/0.04
  have he : (fun t => F (move (z+g) t-move z t)) =
      (fun t => A+B*((move (z+g) t-move z t)-knot0 g)) := by
    ext t
    have hh := (gap_round z (z+g)).2 t
    rw [add_sub_cancel_left,mul_add,mul_one] at hh
    change move (z+g) t-move z t = knot0 g ∨ move (z+g) t-move z t = knot0 g+0.04 at hh
    rcases hh with h|h <;> rw [h] <;> unfold B A <;> ring
  have hi : Integrable (fun t => move (z+g) t-move z t) uniform :=
    (move_mean (z+g)).1.sub (move_mean z).1
  have hj : Integrable (fun t => move (z+g) t-move z t-knot0 g) uniform := hi.sub (integrable_const (knot0 g))
  rw [he]
  refine ⟨(integrable_const A).add (hj.const_mul B),?_⟩
  rw [integral_add (integrable_const A) (hj.const_mul B),integral_const_mul,
    integral_sub hi (integrable_const (knot0 g)),(gap_round z (z+g)).1,
    integral_const,integral_const,probReal_univ,one_smul,one_smul]
  have hh : z+g-z-knot0 g = fraction g*0.04 := by
    linarith only [(between_knots g).2]
  rw [hh]
  unfold B A;ring

end Wits.Gaussian.Local.Charge
