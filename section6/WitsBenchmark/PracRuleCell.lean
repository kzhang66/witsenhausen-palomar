/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleGaussian
public import WitsBenchmark.PracRulePoly

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def center (c : Piece) := (c.1+c.2.1)/2
def half (c : Piece) := (c.2.1-c.1)/2
def stretch (c : Piece) (z : ℂ) := (center c:ℂ) + half c*z
def position (c : Piece) (t : ℝ) := center c + half c*t
def signal (c : Piece) (t : ℝ) := cheb 0 c.2.2 t

def ValidCell (c : Piece) :=
  |center c| ≤ 70.5 ∧ 1.5 < half c ∧ half c < 6.5 ∧ boundedCoeffs c.2.2

variable {c : Piece} {z : ℂ}

theorem inside_disk (hc : ValidCell c) (hz : ‖z‖ ≤ 3.5) :
    ‖stretch c z‖ ≤ 94 ∧ |(stretch c z).im| ≤ 22.75 := by
  obtain ⟨ha,hb,hd,_⟩ := hc
  have hh : 0 < half c := by linarith
  have h1 := mul_le_mul hd.le hz (norm_nonneg _) (by norm_num)
  constructor
  · unfold stretch
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hh]
    linarith only [ha,h1]
  have hi := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) hh.le
  simp only [stretch,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero,zero_add,abs_mul,abs_of_pos hh]
  linarith only [hi,h1]

def integrand (c : Piece) (f : ℝ → ℝ) (z : ℂ) :=
  ((half c:ℂ)*sourceC (stretch c z))*channelC f (stretch c z) (complexPoly 0 c.2.2 z)

theorem cell_entire (c : Piece) (hm : Measurable f) (hf : ∀ t, |f t| ≤ 65) :
    Differentiable ℂ (integrand c f) := by
  have h1 := risk_entire hm hf
  have h2 := poly_diff c.2.2 0
  unfold integrand channelC sourceC stretch
  fun_prop

theorem bound_cell (hc : ValidCell c) (hf : ∀ t, |f t| ≤ 65) (hz : ‖z‖ ≤ 3.5) :
    ‖integrand c f z‖ ≤ 4*10^9 := by
  obtain ⟨ha,hb⟩ := inside_disk hc hz
  obtain ⟨h1,h2⟩ := small_complex hc.2.2.2 hz
  rw [integrand,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hs : |half c| ≤ 6.5 := abs_le.mpr ⟨by linarith [hc.2.1],hc.2.2.1.le⟩
  have hu := mul_le_mul hs (gaussian_norm hb) (norm_nonneg _) (by norm_num)
  exact (mul_le_mul hu (channel_norm hf ha h1.le h2.le) (norm_nonneg _)
    (by norm_num)).trans (by norm_num)

theorem rule_cell (hc : ValidCell c) (hm : Measurable f) (hf : ∀ t, |f t| ≤ 65) :
    |quadrature (realSlice (integrand c f)) -
      (∫ t in (-1:ℝ)..1, realSlice (integrand c f) t)| ≤ error (4*10^9) :=
  disk_rule (by norm_num) (cell_entire c hm hf) (fun _ => bound_cell hc hf)

end Wits.Gaussian.Reference.Rule
