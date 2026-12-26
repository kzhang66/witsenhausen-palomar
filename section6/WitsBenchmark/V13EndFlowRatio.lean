/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11

variable {u v x l r A L d m : ℝ}

theorem near_gauss (y : ℝ) (ha : 1 ≤ A) (hl : 0 ≤ L)
    (hu : |u| ≤ A) (hv : |v| ≤ A) (hd : |u-v| ≤ L/(1+|y|)) :
    gauss (y-u)*Real.exp (-(L*A)) ≤ gauss (y-v) := by
  have hp : 0 < A := by linarith
  have he : |y-(u+v)/2| ≤ (1+|y|)*A := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [abs_add_le u v,abs_nonneg y]
  have h : |(u-v)*(y-(u+v)/2)| ≤ L*A := by
    rw [abs_mul]
    exact (mul_le_mul hd he (abs_nonneg _) (by positivity)).trans_eq
      (by have : 0 < 1+|y| := by positivity
          field_simp)
  rw [gauss,gauss,mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ norm_pos.le
  rw [Real.exp_le_exp]
  linarith only [(abs_le.mp h).2]

theorem sector (_hl : l < r) (hd : 0 < d) (hw : d ≤ r-l)
    (he : x = l ∨ x = r) (y : ℝ) :
    ∃ a b : ℝ, l ≤ a ∧ a < b ∧ b ≤ r ∧ b-a = d/(1+|y|) ∧
    ∀ s ∈ Icc a b, |x-s| ≤ d/(1+|y|) := by
  let w := d/(1+|y|)
  have hp : 0 < w := by unfold w;positivity
  have hu : w ≤ r-l := (div_le_self hd.le (by simp)).trans hw
  rcases he with rfl|rfl
  · refine ⟨x,x+w,le_rfl,by linarith,by linarith,by unfold w;ring,?_⟩
    intro s hs
    change |x-s| ≤ w
    rw [abs_le]
    constructor <;> linarith [hs.1,hs.2]
  · refine ⟨x-w,x,by linarith,by linarith,le_rfl,by unfold w;ring,?_⟩
    intro s hs
    change |x-s| ≤ w
    rw [abs_le]
    constructor <;> linarith [hs.1,hs.2]

theorem edge_integral {g : ℝ → ℝ} (hc : Continuous g) (hn : ∀ u, 0 ≤ g u)
    (hl : l < r) (hd : 0 < d) (hw : d ≤ r-l) (he : x = l ∨ x = r)
    {b y : ℝ} (hh : ∀ s ∈ Icc l r, |x-s| ≤ d/(1+|y|) → b ≤ g s) :
    d/(1+|y|)*b ≤ ∫ s in l..r, g s := by
  obtain ⟨i,j,hi,hij,hj,hw',ht⟩ := sector hl hd hw he y
  have hh' : (∫ s in i..j, b) ≤ ∫ s in i..j, g s :=
    intervalIntegral.integral_mono_on hij.le intervalIntegrable_const
      (hc.intervalIntegrable _ _) (fun s hs => hh s ⟨hi.trans hs.1,hs.2.trans hj⟩ (ht s hs))
  rw [intervalIntegral.integral_const,smul_eq_mul,hw'] at hh'
  exact hh'.trans (intervalIntegral.integral_mono_interval hi hij.le hj
    (.of_forall hn) (hc.intervalIntegrable _ _))

end Wits.Gaussian.V13.Flow
