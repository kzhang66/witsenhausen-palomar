/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracMassSite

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

def move (a t : ℝ) := 0.04*knot (a/0.04) t
def increment (a t : ℝ) := move a t-a

theorem increment_eq (a t : ℝ) : increment a t = 0.04*err (a/0.04) t := by
  unfold increment move err;ring

theorem move_int (f : ℝ → ℝ) (a : ℝ) : Integrable (fun t => f (increment a t)) uniform :=
  (split_knot (a/0.04) (fun j => f (0.04*j-a))).1

theorem move_mean (a : ℝ) :
    Integrable (move a) uniform ∧ (∫ t, move a t ∂uniform)=a ∧
    (∫ t, increment a t^2 ∂uniform) ≤ 0.04^2/4 := by
  obtain ⟨hi,he⟩ := split_knot (a/0.04) (fun j => 0.04*j)
  refine ⟨hi,he.trans ?_,?_⟩
  · unfold Int.fract;ring
  have hj := err_variance (a/0.04)
  simp_rw [increment_eq,mul_pow]
  rw [integral_const_mul,hj.2.1]
  linarith only [hj.2.2]

theorem shift_price (a : ℝ) (hk : 0 ≤ k)
    (hh : ∀ e, f e ≤ f 0+c*e+k*e^2) :
    Integrable (fun t => f (increment a t)) uniform ∧
    (∫ t, f (increment a t) ∂uniform) ≤ f 0 + k*0.04^2/4 := by
  have hu := move_int f a
  have hv : Integrable (increment a) uniform := move_int id a
  have hw := move_int (fun z => z^2) a
  have h1 : (∫ t, increment a t ∂uniform)=0 := by
    simp_rw [increment_eq,integral_const_mul,(err_mean _).2,mul_zero]
  have hx := integral_mono hu (((integrable_const (μ:=uniform) (f 0)).add
    (hv.const_mul c)).add (hw.const_mul k)) (fun t => hh _)
  simp only [Pi.add_apply] at hx
  erw [integral_add ((integrable_const _).add (hv.const_mul c)) (hw.const_mul k),
    integral_add (integrable_const _) (hv.const_mul c),integral_const_mul,integral_const_mul,
    integral_const,probReal_univ,one_smul,h1] at hx
  exact ⟨hu,by linarith only [hx,mul_le_mul_of_nonneg_left (move_mean a).2.2 hk]⟩

theorem gap_round (a b : ℝ) :
    (∫ t, (move b t-move a t) ∂uniform)=b-a ∧
    ∀ t, move b t-move a t=0.04*⌊(b-a)/0.04⌋ ∨
         move b t-move a t=0.04*(⌊(b-a)/0.04⌋+1) := by
  refine ⟨by rw [integral_sub (move_mean b).1 (move_mean a).1,(move_mean a).2.1,(move_mean b).2.1],?_⟩
  intro t
  rw [move,move,← mul_sub,sub_div]
  rcases knot_integer (b/0.04) (a/0.04) t with h|h
  · left;unfold knot;congr 1;exact_mod_cast h
  right;unfold knot;congr 1;exact_mod_cast h

end Wits.Gaussian.Local.Sites
