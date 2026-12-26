/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracGuarded

@[expose] public section

/-! ### PracAcross -/
section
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

variable {b c : ℝ}

def profileResidual (h : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  if R h a < 0.16 ∧ R h b < 0.16 ∧ b-a ≤ 8 then 0.45
  else max (restraint h a x) (restraint h b x)

def betweenCost (h : ℝ → ℝ) (a b x : ℝ) :=
  min (min (profileAt h a x) (profileAt h b x)) (profileResidual h a b x)

theorem between_cap (h : ℝ → ℝ) (a b x : ℝ) : betweenCost h a b x ≤ 0.45 := by
  refine le_trans (min_le_right _ _) ?_
  unfold profileResidual
  split
  · exact le_rfl
  exact max_le (restraint_bounds _ _ _).2 (restraint_bounds _ _ _).2

theorem between_high (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hb' : Center (R h) b)
    (hx : x ∈ Icc a b) (hu : 0.35 ≤ R h u) :
    betweenCost h a b x ≤ R h u+0.04*(x-u)^2 := by
  have h1 : betweenCost h a b x ≤ profileAt h a x := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : betweenCost h a b x ≤ profileAt h b x := (min_le_left _ _).trans (min_le_right _ _)
  by_cases he : R h a < 0.16 ∧ R h b < 0.16 ∧ b-a ≤ 8
  · by_cases he1 : |u-a| ≤ 4
    · exact h1.trans (near_incident hc hm hb hg ha he.1 hu he1 x)
    by_cases he2 : |u-b| ≤ 4
    · exact h2.trans (near_incident hc hm hb hg hb' he.2.1 hu he2 x)
    have hh : 4 ≤ |x-u| := by
      rw [le_abs]
      rw [abs_le] at he1 he2
      rcases not_and_or.mp he1 with ht|ht
      · exact Or.inl (by linarith [hx.1])
      rcases not_and_or.mp he2 with hl|hl
      · linarith [he.2.2]
      exact Or.inr (by linarith [hx.2])
    have hh' := pow_le_pow_left₀ (by norm_num) hh 2
    rw [sq_abs] at hh'
    exact (between_cap h a b x).trans (by linarith)
  rcases guarded hc hm hb hg ha hu x with h|h
  · exact h1.trans h
  rcases guarded hc hm hb hg hb' hu x with h'|h'
  · exact h2.trans h'
  apply le_trans (min_le_right _ _)
  rw [profileResidual,if_neg he]
  exact max_le h h'

theorem between_all (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hb' : Center (R h) b)
    (hx : x ∈ Icc a b) (hx' : |x| ≤ 20)
    (hadj : ∀ c, Center (R h) c → |c| ≤ 24 → c ∉ Ioo a b) (u : ℝ) :
    betweenCost h a b x ≤ R h u+0.04*(x-u)^2 := by
  rcases lt_or_ge (R h u) 0.35 with hu|hu
  · obtain ⟨c,hh,hv⟩ := (forced hc hm hb hg).owner hu
    by_cases he : c = a
    · subst c
      exact (min_le_left _ _).trans ((min_le_left _ _).trans (incident hc hm hb hg ha hv x))
    by_cases hf : c = b
    · subst c
      exact (min_le_left _ _).trans ((min_le_right _ _).trans (incident hc hm hb hg hb' hv x))
    apply (between_cap h a b x).trans
    apply remote_price hc hm hb hg hh hv
    by_contra! hs
    have h1 := (separation hc hm hb hg ha hh he).1
    have h2 := (separation hc hm hb hg hb' hh hf).1
    apply hadj c hh (nearby_retained hx' hs)
    rw [abs_lt] at hs
    rw [lt_abs] at h1 h2
    exact ⟨by rcases h1 with h|h <;> linarith [hx.1,hs.2],
      by rcases h2 with h|h <;> linarith [hx.2,hs.1]⟩
  exact between_high hc hm hb hg ha hb' hx hu

end Wits.Gaussian.Local.Low
end
end

/-! ### PracOneSide -/
section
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

theorem outside_all (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hx : |x| ≤ 20)
    (hr : ∀ c, Center (R h) c → |c| ≤ 24 → |c-a| ≤ |x-c|) (u : ℝ) :
    min (profileAt h a x) (restraint h a x) ≤ R h u+0.04*(x-u)^2 := by
  rcases lt_or_ge (R h u) 0.35 with hu|hu
  · obtain ⟨c,hh,hv⟩ := (forced hc hm hb hg).owner hu
    by_cases he : c = a
    · subst c
      exact (min_le_left _ _).trans (incident hc hm hb hg ha hv x)
    refine (min_le_right _ _).trans ((restraint_bounds h a x).2.trans ?_)
    apply remote_price hc hm hb hg hh hv
    by_contra! hs
    linarith only [hs,hr c hh (nearby_retained hx hs),(separation hc hm hb hg ha hh he).1]
  rcases guarded hc hm hb hg ha hu x with h1|h2
  · exact (min_le_left _ _).trans h1
  exact (min_le_right _ _).trans h2

theorem empty_all (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (hx : |x| ≤ 20)
    (hr : ∀ c, Center (R h) c → ¬ |c| ≤ 24) (u : ℝ) :
    0.35 ≤ R h u+0.04*(x-u)^2 := by
  rcases lt_or_ge (R h u) 0.35 with hu|hu
  · obtain ⟨c,hh,hv⟩ := (forced hc hm hb hg).owner hu
    refine le_trans (by norm_num : (0.35:ℝ) ≤ 0.45) (remote_price hc hm hb hg hh hv ?_)
    exact le_of_not_gt fun h => hr c hh (nearby_retained hx h)
  linarith [sq_nonneg (x-u)]

end Wits.Gaussian.Local.Low
end
end
