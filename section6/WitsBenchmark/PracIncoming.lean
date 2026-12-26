/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracLocal
public import WitsBenchmark.PracJoin

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

open Trace

theorem active_inverse (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (hu : u ∈ basin (R h) a)
    (ho : Opt 0.04 (R h) x u) :
    inverseBranch (R h) a x = u ∧ AnalyticAt ℝ (inverseBranch (R h) a) x ∧
    0 < deriv (inverseBranch (R h) a) x ∧
    (0.04+deriv (deriv (R h)) u/2)*deriv (inverseBranch (R h) a) x = 0.04 := by
  have hf := forced hc hm hb hg
  obtain ⟨he,ha,hd,hp⟩ := analytic_branch hf (risk_analytic hc hb hg) hu ho
  refine ⟨he,ha,hp,?_⟩
  have hh := hf.positive (connectedComponentIn_subset (low (R h)) a hu)
  rw [hd.deriv]
  field_simp

theorem physical_branch (ht : T ∈ p.canonical) (hu : u ∈ basin (R (p.fit T)) a)
    (ho : Opt 0.04 (R (p.fit T)) x u) :
    let F := inverseBranch (R (p.fit T)) a
    F x = u ∧ AnalyticAt ℝ F x ∧ 0 < deriv F x ∧
      (0.04+deriv (deriv (R (p.fit T))) u/2)*deriv F x = 0.04 := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  exact active_inverse (post_cont _) (post_mono _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv hu ho

theorem trace_advance (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ho : Opt 0.04 (R h) r u) (hr : r < u) (hu : R h u < 0.35) :
    ∃ b, Center (R h) b ∧ u ∈ basin (R h) b ∧ b-u ∈ Ioo (0:ℝ) 0.972 ∧ R h b < R h u ∧
      (∀ x ∈ Ioc r b, OneSide (R h) b x) ∧ (∀ y ∈ Icc r b,
        AnalyticAt ℝ (inverseBranch (R h) b) y ∧ 0 < deriv (inverseBranch (R h) b) y) ∧
      inverseBranch (R h) b r = u ∧ inverseBranch (R h) b b = b := by
  have hf := forced hc hm hb hg
  obtain ⟨b,h1,h2⟩ := hf.owner hu
  have h3 : b ∈ basin (R h) b := mem_connectedComponentIn h1.1
  have hd : deriv (R h) u < deriv (R h) b := by
    linarith only [hr,h1.2,Wits.stationary ho (hf.diff u).hasDerivAt]
  have h4 := (hf.grad b).lt_iff_lt h2 h3 |>.mp hd
  have h5 : b-u ∈ Ioo (0:ℝ) 0.972 := by
    exact ⟨sub_pos.mpr h4,lt_of_le_of_lt (by rw [abs_sub_comm];apply le_abs_self)
      ((hf.radius h1 h2).trans reach_bounds.2)⟩
  have h6 : R h b < R h u := by
    have he := hf.increase h1 h2
    have hh : 0 < (0.35-R h b)*(|u-b|/0.972)^2 := by
      have hv := sub_pos.mpr h1.1
      have hx := abs_pos.mpr (sub_ne_zero.mpr h4.ne)
      positivity
    linarith only [he,hh]
  have hk : (0:ℝ)<0.04 := by norm_num
  have hex (x : ℝ) : ∃ v, Opt 0.04 (R h) x v := by
    obtain ⟨v,hv⟩ := last_exists hk hf.diff.continuous (R_nn h) x
    exact ⟨v,hv.1⟩
  have h7 : Opt 0.04 (R h) b b := by
    obtain ⟨v,hv⟩ := hex b
    exact wins_every hc hm hb hg h1 hv ▸ hv
  have hi (x : ℝ) (hx : x ∈ Ioc r b) : OneSide (R h) b x := by
    apply one_of_all hf (hex _)
    intro v hv
    have hl := ordered hk hx.1 ho hv
    have hh : v ≤ b := by
      rcases hx.2.eq_or_lt with he|he
      · subst x;exact (wins_every hc hm hb hg h1 hv).le
      exact ordered hk he hv h7
    exact isPreconnected_connectedComponentIn.ordConnected.out h2 h3 ⟨hl,hh⟩
  have hs := active_inverse hc hm hb hg h2 ho
  refine ⟨b,h1,h2,h5,h6,hi,?_,hs.1,(active_inverse hc hm hb hg h3 h7).1⟩
  intro y hy
  rcases hy.1.eq_or_lt with he|he
  · subst y;exact ⟨hs.2.1,hs.2.2.1⟩
  obtain ⟨v,hv⟩ := hex y
  have ht := active_inverse hc hm hb hg ((hi y ⟨he,hy.2⟩).2 v hv) hv
  exact ⟨ht.2.1,ht.2.2.1⟩

end Wits.Gaussian.Local.Low
