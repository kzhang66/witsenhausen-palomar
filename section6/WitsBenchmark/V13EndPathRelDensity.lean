/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathTilted

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}
variable {ν : Measure Ω} [IsFiniteMeasure ν] {N c d : ℝ}

def multiplier (ν : Measure Ω) (U V : Ω → ℝ) (a c d : ℝ) :=
  gauss d^2/mass ν U V a c

def excess (μ ν : Measure Ω) (U V : Ω → ℝ) (a c x : ℝ) :=
  (mass μ U V a (c+x)-mass ν U V a (c+x))/mass ν U V a (c+x)

theorem excess_ratio (h : Data ν U V N) (μ : Measure Ω) (a c x : ℝ) :
    1+excess μ ν U V a c x = mass μ U V a (c+x)/mass ν U V a (c+x) := by
  rw [excess,sub_div,div_self (mass_pos h _ _).ne']
  ring

theorem shifted_product (c d x : ℝ) :
    gauss (c+x-(c-d))*gauss (c+x-(c+d))*Real.exp (x^2/2) =
    gauss d^2*Real.exp (-x^2/2) := by
  unfold gauss
  rw [mul_mul_mul_comm, mul_assoc,←Real.exp_add,←Real.exp_add,
    mul_pow, sq unitFactor,sq (Real.exp _),mul_assoc (unitFactor*unitFactor) _ _,←Real.exp_add,←Real.exp_add]
  congr 2
  ring

theorem proportional (h : Data μ U V M) (h' : Data ν U V N) (a c d x : ℝ) :
    w μ U V a (c-d) (c+d) (c+x) =
      multiplier ν U V a c d*Real.exp (-x^2/2) / generating ν U V a c x /
        (1+excess μ ν U V a c x) := by
  rw [likelihood_ratio h',cumulant,Real.exp_sub,Real.exp_add,
    Real.exp_log (mass_pos h' _ _),Real.exp_log (mass_pos h' _ _),excess_ratio h']
  have hm := mass_pos h a (c+x)
  have hn := mass_pos h' a (c+x)
  have hz := mass_pos h' a c
  unfold w multiplier
  field_simp
  have he := shifted_product c d x
  simp only [add_sub_sub_cancel,add_sub_add_left_eq_sub] at he
  rw [show c+x-(c-d) = x+d by ring,show c+x-(c+d) = x-d by ring,show -(x^2/2) = -x^2/2 by ring]
  linear_combination he

theorem scalar_ratio {K t x B q g r : ℝ} (hK : 0 < K) (ht : 0 < t)
    (hx : 0 < x) (hg : 1 ≤ t*g) (hr : t*g ≤ B)
    (hq : 1 ≤ q) (hu : q ≤ r) :
    K*t*x*(B⁻¹/r) ≤ K*x/g/q ∧ K*x/g/q ≤ K*t*x := by
  have hg' : 0 < g := pos_of_mul_pos_right (by linarith : 0 < t*g) ht.le
  have hq' : 0 < q := by linarith
  have hb : 0 < B := by linarith
  have hr' : 0 < r := by linarith
  constructor
  · field_simp
    nlinarith
  · field_simp
    nlinarith

end Wits.Gaussian.V13.FixedPath
