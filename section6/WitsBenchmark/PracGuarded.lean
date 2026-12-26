/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBinCost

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

variable {b c : ℝ}

def restraint (h : ℝ → ℝ) (a x : ℝ) : ℝ :=
  if R h a < 0.16 ∧ |x-a| ≤ 4 ∧
    ((a ≤ x ∧ rightPart h a < 0.0145) ∨ (x ≤ a ∧ leftPart h a < 0.0145)) then
     min 0.45 (0.35+0.04*(5.2-|x-a|)^2)
  else 0.35

theorem restraint_bounds (h : ℝ → ℝ) (a x : ℝ) :
    0.35 ≤ restraint h a x ∧ restraint h a x ≤ 0.45 := by
  unfold restraint
  split
  · exact ⟨le_min (by norm_num) (le_add_of_nonneg_right (by positivity)),min_le_left _ _⟩
  norm_num

theorem near_incident (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hr : R h a < 0.16)
    (hu : 0.35 ≤ R h u) (hd : |u-a| ≤ 4) (x : ℝ) :
    profileAt h a x ≤ R h u+0.04*(x-u)^2 := by
  rw [profileAt,if_pos hr]
  exact (general_rows hc hm hb hg ha hr).1 u x (.inr ⟨hu,hd⟩)

theorem guarded (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a)
    (hu : 0.35 ≤ R h u) (x : ℝ) :
    profileAt h a x ≤ R h u+0.04*(x-u)^2 ∨ restraint h a x ≤ R h u+0.04*(x-u)^2 := by
  unfold restraint
  have h0 := sq_nonneg (x-u)
  split
  next h1 =>
    obtain ⟨hr,hx,ht⟩ := h1
    by_cases hd : |u-a| ≤ 4
    · exact Or.inl (near_incident hc hm hb hg ha hr hu hd x)
    right
    have hh := (general_rows hc hm hb hg ha hr).2
    by_cases hg' : 5.2 ≤ |u-a|
    · apply le_trans (min_le_right _ _)
      have hl : 5.2-|x-a| ≤ |x-u| := by
        linarith only [hg',abs_sub_le u x a,abs_sub_comm u x]
      have hs := pow_le_pow_left₀ (by linarith only [hx]) hl 2
      rw [sq_abs] at hs
      linarith only [hu,hs]
    apply le_trans (min_le_left _ _)
    rw [abs_le] at hd
    rw [not_le,abs_lt] at hg'
    rcases ht with ⟨hx',hR⟩|⟨hx',hL⟩
    · rcases not_and_or.mp hd with h2|h2
      · nlinarith [show 4 ≤ x-u by linarith]
      linarith only [hh.1 hR u ⟨by linarith,by linarith⟩,h0]
    rcases not_and_or.mp hd with h2|h2
    · linarith only [hh.2 hL u ⟨by linarith,by linarith⟩,h0]
    nlinarith [show 4 ≤ u-x by linarith]
  exact Or.inr (by linarith)

theorem nearby_retained (hx : |x| ≤ 20) (hc : |x-c| < 3.45) : |c| ≤ 24 := by
  have ht := abs_sub_le c x 0
  rw [sub_zero,sub_zero,abs_sub_comm c x] at ht
  linarith

end Wits.Gaussian.Local.Low
