/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseStripCost_M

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

def window (k : ℤ) := Ioc (grid125 k-0.004) (grid125 k+0.004)

theorem window_pairwise : PairwiseDisjoint (↑retained125 : Set ℤ) window := by
  intro i _ j _ hne
  rw [Function.onFun,Set.disjoint_left]
  intro x hx hy
  simp only [window,mem_Ioc,grid125] at hx hy
  have h : i < j+1 := by
    exact_mod_cast (show (i:ℝ) < j+1 by linarith only [hx.1,hy.2])
  have h' : j < i+1 := by
    exact_mod_cast (show (j:ℝ) < i+1 by linarith only [hx.2,hy.1])
  omega

theorem symmetric_mesh {g : ℝ → ℝ} {c y : ℝ} (hg : Continuous g)
    (hb : ∀ x : ℝ, |x-y| ≤ 0.004 → 2*c ≤ g x+g (2*y-x)) :
    c/125 ≤ ∫ x in Ioc (y-0.004) (y+0.004), g x := by
  have hl : y-0.004 ≤ y+0.004 := by linarith
  have hr : Continuous (fun x => g (2*y-x)) := by fun_prop
  have hh := intervalIntegral.integral_mono_on hl
    (intervalIntegrable_const (μ:=volume) (c:=2*c))
    ((hg.add hr).intervalIntegrable _ _) (fun x hx => hb x
      (abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩))
  change (∫ _ in y-0.004..y+0.004, 2*c) ≤
    ∫ x in y-0.004..y+0.004, g x+g (2*y-x) at hh
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_add
    (hg.intervalIntegrable _ _) (hr.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left,show 2*y-(y-0.004) = y+0.004 by ring,
    show 2*y-(y+0.004) = y-0.004 by ring,intervalIntegral.integral_of_le hl] at hh
  linarith only [hh]

theorem weighted_mesh {f g : ℝ → ℝ} (hg : Continuous g) (hi : Integrable g)
    (hp : ∀ x, 0 ≤ g x)
    (hb : ∀ y x : ℝ, |x-y| ≤ 0.004 → 2*f y ≤ g x+g (2*y-x)) :
    (∑ k ∈ retained125, f (grid125 k))/125 ≤ ∫ x, g x := by
  have hh := integral_biUnion_finset retained125 (fun _ _ => measurableSet_Ioc)
    window_pairwise (fun _ _ => hi.integrableOn)
  rw [Finset.sum_div]
  refine le_trans ?_ (setIntegral_le_integral (s:=⋃ k ∈ retained125, window k)
    hi (.of_forall hp))
  unfold window
  rw [hh]
  exact Finset.sum_le_sum fun k _ => symmetric_mesh hg (hb (grid125 k))

theorem mirror_bell {r : ℝ} (hr : |r| ≤ 0.004) (d : ℝ) :
    2*gauss d ≤ 1.001*(gauss (d+r)+gauss (d-r)) := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at hs
  have he : Real.exp (r^2/2) ≤ 1.001 := by
    refine (Real.exp_le_exp.mpr (by linarith only [hs] : r^2/2 ≤ 0.00001)).trans ?_
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have h₁ : 2 ≤ Real.exp (-(d*r))+Real.exp (d*r) := by
    linarith only [Real.add_one_le_exp (-(d*r)),Real.add_one_le_exp (d*r)]
  have hp (x) : 0 < gauss x := mul_pos norm_pos (Real.exp_pos _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (add_pos (hp _) (hp _)).le)
  refine (mul_le_mul_of_nonneg_right h₁ (hp d).le).trans_eq ?_
  unfold gauss
  rw [add_mul,mul_add,mul_left_comm (Real.exp (-(d*r))),
    mul_left_comm (Real.exp (d*r)),mul_left_comm (Real.exp (r^2/2)),
    mul_left_comm (Real.exp (r^2/2)) unitFactor]
  simp only [←Real.exp_add]
  ring_nf

end Ellipse

end Wits.Gaussian.V14.Phase
