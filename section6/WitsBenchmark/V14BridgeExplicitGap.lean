/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleData_M
public import WitsBenchmark.V14BridgeTailFloor
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

/- An unconditional quantitative strengthening of the left half of Eq. (6.4).
   Only the boundedness and the flat right tail of I94 are used here.
   No numerical trace, localization or external floating-point comparison. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.TailPair
open Reference
set_option maxHeartbeats 3200000
set_option maxRecDepth 4500

theorem bounded_posterior (p : Parameters) (y : ℝ) : |recv p y| ≤ 76 := by
  let ν := p.source.map I94
  haveI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff reference_meas.aemeasurable).mpr inferInstance
  have h : ∀ᵐ v ∂ν, |v| ≤ 76 :=
    (ae_map_iff reference_meas.aemeasurable (measurableSet_le measurable_id.abs measurable_const)).mpr
      (.of_forall reference_bound)
  change |post ν y| ≤ 76
  rw [post,abs_div,abs_of_pos (Zpos ν y),div_le_iff₀ (Zpos ν y),Z,← integral_const_mul,M]
  apply (abs_integral_le_integral_abs).trans
  apply integral_mono_ae (Mint ν y).abs ((Zint ν y).const_mul _)
  filter_upwards [h] with v hv
  rw [abs_mul,abs_of_pos (Wpos y v)]
  exact mul_le_mul_of_nonneg_right hv (Wpos _ _).le

theorem specific_risk :
    R (recv classical) (tail+1e-6) + R (recv classical) (tail-1e-6) ≤
    2*R (recv classical) tail + (23104+2)*(1e-6)^2 := by
  haveI : IsProbabilityMeasure (classical.source.map I94) :=
    (Measure.isProbabilityMeasure_map_iff reference_meas.aemeasurable).mpr inferInstance
  refine risk_pair (post_mono _) (post_cont _) (B:=76) (by norm_num) ?_ (by norm_num) ?_
  · intro y
    have hb := abs_le.mp (bounded_posterior classical y)
    have ht : 0 < tail ∧ tail ≤ 76 := by norm_num [tail]
    have hs : |tail-recv classical y| ≤ 152 := by
      rw [abs_le];constructor <;> linarith only [hb.1,hb.2,ht.1,ht.2]
    have hh := sq_le_sq.mpr (hs.trans (le_abs_self _))
    norm_num at hh
    exact hh
  · intro y
    exact (bounded_posterior classical y).trans (le_add_of_nonneg_left (by positivity))

def regret (T : ℝ → ℝ) (x : ℝ) :=
  row (classical.k^2) (R (recv classical)) x (I94 x) -
    row (classical.k^2) (R (recv classical)) x (T x)

theorem one_interval {T : ℝ → ℝ}
    (hm : ∀ x, Opt (classical.k^2) (R (recv classical)) x (T x)) :
    (∀ x ∈ Icc (70.51:ℝ) (70.51+0.24), 1.8e-8 ≤ regret T x) ∨
    (∀ y ∈ Icc (71.5:ℝ) (71.5+0.24), 1.8e-8 ≤ regret T y) := by
  by_cases ha : ∀ x ∈ Icc (70.51:ℝ) (70.51+0.24), 1.8e-8 ≤ regret T x
  · exact Or.inl ha
  push_neg at ha
  obtain ⟨x,hx,hg⟩ := ha
  right
  intro y hy
  have h₁ := hm x (tail-1e-6)
  have h₂ := hm y (tail+1e-6)
  unfold regret at hg ⊢
  rw [reference_tail x (by linarith only [hx.1])] at hg
  rw [reference_tail y (by linarith only [hy.1])]
  unfold row at hg h₁ h₂ ⊢
  rw [show classical.k = 1/5 by rfl] at hg h₁ h₂ ⊢
  linarith only [h₁,h₂,hg,hx.2,hy.1,specific_risk]

theorem eq_6_4_left_explicit :
    4.32e-55 ≤ benchmark - classical.optimum := by
  obtain ⟨T,ht,ha,hg⟩ := excess_formula classical.Kpos classical.source_moment.1
    (reference_feasible classical)
  have hm : ∀ x, Opt (classical.k^2) (R (recv classical)) x (T x) := fun x => (ht x).1
  have hi : Integrable (regret T) classical.source :=
    (row_int (reference_feasible classical) _).sub (row_int ha _)
  have hn : ∀ x, 0 ≤ regret T x := fun x => sub_nonneg.mpr (hm x (I94 x))
  change (∫ x, regret T x ∂classical.source) ≤ benchmark-classical.optimum at hg
  apply le_trans _ hg
  rcases one_interval hm with h|h
  · exact price_floor hi hn (a:=70.51) (by norm_num) (by norm_num) h
  · exact price_floor hi hn (a:=71.5) (by norm_num) (by norm_num) h

end Wits.Gaussian.V14.TailPair
