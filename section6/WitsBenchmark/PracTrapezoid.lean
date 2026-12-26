/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracDenPair_M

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

def ordinate (g x y a b : ℝ) := (b-a)*(2*unitFactor*g^3/(den g a x y+den g b x y))

theorem core_pair (hx : 0 < x) (hy : 0 < y) (hg : 0 ≤ g) (hab : a < b)
    (ht : t ∈ Icc a b) :
    4*unitFactor*g^3/(den g a x y+den g b x y) ≤ core g t x y + core g (a+b-t) x y := by
  have he := reciprocal_bound (den_pos hx hy _ _) (den_pos hx hy _ _) (den_pair hx hy hab ht g)
  rw [core_formula hx hy,core_formula hx hy]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left he
    (mul_nonneg norm_pos.le (pow_nonneg hg 3))).trans (le_of_eq ?_)) <;> ring

theorem continuous_core (hx : 0 < x) (hy : 0 < y) (g : ℝ) :
    Continuous (fun t => core g t x y) := by
  simp_rw [core_formula hx hy]
  exact continuous_const.div (by unfold den;fun_prop) (fun t => (den_pos hx hy g t).ne')

theorem trapezoid (hx : 0 < x) (hy : 0 < y) (hg : 0 ≤ g) (hab : a < b) :
    ordinate g x y a b ≤ ∫ t in a..b, core g t x y := by
  let f (t : ℝ) := core g t x y
  have hf : Continuous f := continuous_core hx hy g
  have hi := hf.intervalIntegrable (μ:=volume) a b
  have hj := (show Continuous (fun t => f (a+b-t)) by fun_prop).intervalIntegrable (μ:=volume) a b
  have hh := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const (hi.add hj)
    (fun _ ht => core_pair hx hy hg hab ht)
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_add hi hj,
    intervalIntegral.integral_comp_sub_left f,add_sub_cancel_right,add_sub_cancel_left] at hh
  unfold ordinate
  change _ ≤ ∫ t in a..b, f t
  have he : 4*unitFactor*g^3/(den g a x y+den g b x y) =
      2*(2*unitFactor*g^3/(den g a x y+den g b x y)) := by ring
  rw [he] at hh
  linarith only [hh]

end Wits.Gaussian.Local.Charge
