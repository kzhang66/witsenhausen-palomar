/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseMeshMoments
public import WitsBenchmark.V14PhaseEllipseStripCost_M
public import WitsBenchmark.V13EndPathWDifference
public import WitsBenchmark.V13EndFlowKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {u y h b H B : ℝ}

def kernelReal (q : Bool) (h y u : ℝ) := if q then V13.Flow.D h y u else V13.Flow.E h y u
def scaleInterior (u y : ℝ) := gauss (y-u)*(1+|y-u|)

theorem kernelReal_abs (hu : |u| ≤ 45) (hh : |h| ≤ 45) (y : ℝ) (q : Bool) :
    |kernelReal q h y u| ≤ 91*scaleInterior u y := by
  have h₁ := (abs_sub _ _).trans (add_le_add hu hh)
  have hp := bell_positive (y-u)
  cases q
  · rw [kernelReal,if_neg (by decide),V13.Flow.E,abs_mul,abs_of_pos hp,scaleInterior]
    linarith only [mul_le_mul_of_nonneg_right h₁ hp.le,hp,mul_nonneg hp.le (abs_nonneg (y-u))]
  rw [kernelReal,if_pos rfl,V13.Flow.D,abs_mul,abs_of_pos hp,scaleInterior]
  have he : |1+(u-h)*(y-u)| ≤ 91*(1+|y-u|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_mul]
    linarith only [mul_le_mul_of_nonneg_right h₁ (abs_nonneg (y-u)),abs_nonneg (y-u)]
  exact (mul_le_mul_of_nonneg_right he hp.le).trans_eq (by ring)

theorem kernelReal_change (h b u y : ℝ) (q : Bool) :
    |kernelReal q b y u-kernelReal q h y u| ≤ |b-h| * scaleInterior u y := by
  have hp := bell_positive (y-u)
  cases q
  · rw [kernelReal,kernelReal,if_neg (by decide),if_neg (by decide),V13.Flow.E,V13.Flow.E,←sub_mul,
      sub_sub_sub_cancel_left,abs_mul,abs_sub_comm h b,abs_of_pos hp,scaleInterior]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hp.le
      (le_add_of_nonneg_right (abs_nonneg _))) (abs_nonneg _)
  rw [kernelReal,kernelReal,if_pos rfl,if_pos rfl,V13.Flow.D,V13.Flow.D,←sub_mul,add_sub_add_left_eq_sub,
    ←sub_mul,sub_sub_sub_cancel_left,abs_mul,abs_mul,abs_sub_comm h b,abs_of_pos hp,scaleInterior]
  linarith only [mul_nonneg (abs_nonneg (b-h)) hp.le]

theorem mesh_columnMax (hy : |y| ≤ 57) : columnMax y ≤ 5*10^14 := by
  have hh : 1+widthY y ≤ 108 := by unfold widthY;linarith only [hy]
  rw [columnMax,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hh (damp_mesh hy)
    (damp_pos y).le (by norm_num)) (by norm_num : (0:ℝ) ≤ 2*10^12)).trans (by norm_num)

theorem test_change (hu : |u| ≤ 45) (hy : |y| ≤ 57) (hh : |h| ≤ 45)
    (hb : |b-h| < 1/10^31) (hd : |B-H| < 1/10^13) (hB : |B| ≤ columnMax y) (q : Bool) :
    |kernelReal q b y u*B-kernelReal q h y u*H| ≤ (1/10^11)*scaleInterior u y := by
  have hs : 0 ≤ scaleInterior u y := mul_nonneg (bell_positive _).le (by positivity)
  have h₁ := mul_le_mul (kernelReal_abs hu hh y q) hd.le (abs_nonneg _) (by positivity)
  have h₂ := (kernelReal_change h b u y q).trans (mul_le_mul_of_nonneg_right hb.le hs)
  have h₃ := mul_le_mul h₂ (hB.trans (mesh_columnMax hy)) (abs_nonneg _) (by positivity)
  rw [show kernelReal q b y u*B-kernelReal q h y u*H =
    (kernelReal q b y u-kernelReal q h y u)*B+kernelReal q h y u*(B-H) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [h₁,h₃,hs]

theorem end_change (hu : |u| ≤ 45) (hy : |y| ≤ 57) (hh : |h| ≤ 45)
    (hb : |b| ≤ 45) (hd : |b-h| < 1/10^31) :
    |forceFactor u y b*gauss (y-u)-forceFactor u y h*gauss (y-u)| ≤
      (1/10^11)*scaleInterior u y := by
  have hp := bell_positive (y-u)
  have he := (factor_lipschitz hu (hy.trans (by norm_num)) hb hh).1
  have hi : |forceFactor u y b-forceFactor u y h| ≤ 1/10^11 := by linarith only [hd,he]
  rw [←sub_mul,abs_mul,abs_of_pos hp,scaleInterior]
  exact mul_le_mul hi (le_mul_of_one_le_right hp.le
    (le_add_of_nonneg_right (abs_nonneg _))) hp.le (by norm_num)

theorem observed_change {f g : ℝ → ℝ}
    (hb : ∀ y, |y| ≤ 57 → |f y-g y| ≤ (1/10^11)*scaleInterior u y) :
    |(∑ k ∈ retained125, f (grid125 k))/125 - (∑ k ∈ retained125, g (grid125 k))/125| <
      1/10^9 := by
  rw [←sub_div,←Finset.sum_sub_distrib,abs_div,abs_of_pos (by norm_num : (0:ℝ)<125)]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk =>
      hb _ (inside125 hk))) (by norm_num)) ?_
  rw [←Finset.mul_sum]
  simp only [scaleInterior,mul_add,mul_one,Finset.sum_add_distrib]
  obtain ⟨h₁,h₂⟩ := mesh_moments u
  linarith only [h₁,h₂]

end Ellipse

end Wits.Gaussian.V14.Phase
