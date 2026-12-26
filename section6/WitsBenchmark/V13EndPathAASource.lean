/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAANormal
public import WitsBenchmark.V13EndPathAARay
public import WitsBenchmark.V13EndPathWGaussian_M
public import WitsBenchmark.V13EndPathZFiniteError

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

def source430 (x : ℝ) :=
  (normalizer430:ℤ)*expa430 (-(x^2/50))/(5*(d430:ℤ))
def weight430 (θ : ℝ) (i : Fin 13) (j : Fin 48) :=
  ⌊(source430 (nodePoint θ i j):ℝ)*phaseLength θ i*ruleCoeff j/2⌋

theorem source430_eq (x : ℝ) :
    source430 x = sf430 (val430 normalizer430*val430 (expa430 (-(x^2/50)))/5) := by
  have hd := d430_pos
  have he : val430 normalizer430*val430 (expa430 (-(x^2/50)))/5*d430 =
      (((normalizer430:ℤ)*expa430 (-(x^2/50)):ℤ):ℝ)/((5*(d430:ℤ):ℤ):ℝ) := by
    unfold val430
    push_cast
    field_simp
  rw [sf430,he,floor_divided (by norm_num [d430] : (0:ℤ)<5*d430),source430]

theorem phase_source (hx : |x| ≤ 50) :
    |val430 (source430 x)-sourcePdf x| ≤ 1026*eps430 := by
  have he : -(x^2/50) ∈ Icc (-100:ℝ) 0 := by
    rw [mem_Icc]
    constructor <;> nlinarith [(abs_le.mp hx).1,(abs_le.mp hx).2]
  have hg := (product_gap phase_constant.1 (phaseFactor he.2)
    (val430 (expa430 (-(x^2/50)))) unitFactor).trans
    (add_le_add (expa_check he).2 phase_constant.2)
  rw [source430_eq,sourcePdf,sourceShape,div_mul_eq_mul_div]
  refine (abs_sub_le _ (val430 normalizer430*val430 (expa430 (-(x^2/50)))/5) _).trans
    ((add_le_add (phase_width _) le_rfl).trans ?_)
  rw [←sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<5)]
  linarith only [hg,eps430_pos]

theorem weight430_eq (θ : ℝ) (i : Fin 13) (j : Fin 48) :
    weight430 θ i j = sf430 (ruleCoeff j*(phaseLength θ i/2)*
      val430 (source430 (nodePoint θ i j))) := by
  have hs := d430_pos
  rw [weight430,sf430,val430]
  congr 1
  field_simp

theorem node_scale (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    ruleCoeff j*(phaseLength θ i/2) ∈ Icc (0:ℝ) 10 := by
  refine ⟨(by norm_num : (0:ℝ) ≤ 0.00658).trans (grid_weight ht i j).le,?_⟩
  have hw := (le_abs_self (ruleCoeff j)).trans
    ((Finset.single_le_sum (f:=fun l => |ruleCoeff l|) (fun l _ => abs_nonneg _)
    (Finset.mem_univ j)).trans weights_norm)
  exact (mul_le_mul hw (show phaseLength θ i/2 ≤ 9.04/2 by linarith [(lengths ht i).2])
    (by linarith [(lengths ht i).1]) (by norm_num)).trans (by norm_num)

theorem node_weight_error (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    |val430 (weight430 θ i j)-nodeWeight θ i j| ≤ 10261*eps430 := by
  have hx : |nodePoint θ i j| < 50 := cell_radius ht (phase_point ht i (nodes_checked j).2.le)
  rw [weight430_eq,nodeWeight]
  refine (abs_sub_le _ (ruleCoeff j*(phaseLength θ i/2)*
      val430 (source430 (nodePoint θ i j))) _).trans
    ((add_le_add (phase_width _) le_rfl).trans ?_)
  rw [←mul_sub,abs_mul,abs_of_nonneg (node_scale ht i j).1]
  have hh := mul_le_mul (node_scale ht i j).2 (phase_source hx.le) (abs_nonneg _) (by norm_num)
  linarith only [hh]

end Wits.Gaussian.V13.FixedPath
