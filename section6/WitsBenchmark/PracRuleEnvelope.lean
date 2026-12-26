/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleBellStrip

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {ι : Type} [Fintype ι] {m u : ι → ℝ} {z : ℂ}

theorem strip_sum (h : Cloud m u) {j : ℤ} (ht : |t| ≤ 2)
    (hw : z ∈ Metric.closedBall ((j:ℂ)+(t:ℂ)) 24) :
    ‖common z‖*bulk m u z ≤ 3*envBand j := by
  rw [bulk,Finset.mul_sum]
  have he := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    strip_wave (h.mass i) (h.signal i) ht hw
  rw [← Finset.sum_mul] at he
  have hp := env_pos j
  exact he.trans ((mul_le_mul_of_nonneg_right h.total (by positivity)).trans (by linarith only [hp]))

theorem density_strip (h : Cloud m u) : StripCap (analyticMass m u) (fun j => 3*envBand j) := by
  refine ⟨fun _ => (mass_diff _ _).differentiableOn,?_,env_sum.1.mul_left 3⟩
  intro j t ht z hw
  exact (mass_major h z).trans (strip_sum h ht hw)

theorem price_strip (h : Cloud m u) : StripCap (analyticCost m u) (fun j => 420000*envBand j) := by
  refine ⟨cost_disk h,?_,env_sum.1.mul_left 420000⟩
  intro j t ht z hw
  have hi : |z.im| ≤ 24 := imag_disk (t:=j+t) (by
    rw [Complex.ofReal_add,Complex.ofReal_intCast];exact hw)
  exact (cost_major h hi).trans ((mul_le_mul_of_nonneg_right (strip_sum h ht hw)
    (by norm_num : (0:ℝ) ≤ 140000)).trans_eq (by ring))

theorem cloud_mesh (h : Cloud m u) :
    |meshSum (analyticMass m u) - ∫ x, realAxis (analyticMass m u) x| < 1/10^40 ∧
    |meshSum (analyticCost m u) - ∫ x, realAxis (analyticCost m u) x| < 1/10^37 :=
  ⟨mesh_mass (density_strip h) ((env_sum_scaled (by norm_num : (0:ℝ) ≤ 3)).trans (by norm_num)),
    mesh_price (price_strip h) ((env_sum_scaled (by norm_num : (0:ℝ) ≤ 420000)).trans (by norm_num))⟩

end Wits.Gaussian.Reference.Rule
