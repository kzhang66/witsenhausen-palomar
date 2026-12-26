/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracMove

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

theorem turn_jets (hf : Forced (R h)) (hc : Continuous h) (he : |e|=1) (a d : ℝ) :
    deriv (R (turn h a e)) d = e*deriv (R h) (a+e*d) ∧
    deriv (deriv (R (turn h a e))) d = deriv (deriv (R h)) (a+e*d) := by
  have hs : e^2=1 := by rw [← sq_abs,he,one_pow]
  have ht : R (turn h a e) = path (R h) a e := funext (turn_risk hc he a)
  have hh : deriv (R (turn h a e)) = fun x => e*deriv (R h) (a+e*x) := by
    rw [ht]
    exact funext (path_deriv hf.diff a e)
  rw [hh]
  refine ⟨rfl,HasDerivAt.deriv ?_⟩
  refine HasDerivAt.congr_deriv ((((hf.diff₂ _).hasDerivAt.comp d (((hasDerivAt_id' d).const_mul e).const_add a)).const_mul e)) (Eq.symm ?_)
  rw [mul_one]
  linear_combination -deriv (deriv (R h)) (a+e*d)*hs

theorem turn_component (hc : Continuous h) (hf : Forced (R h))
    (ha : Center (R h) a) (he : |e|=1) (hu : a+e*d ∈ basin (R h) a) :
    Forced (R (turn h a e)) ∧ Center (R (turn h a e)) 0 ∧ d ∈ basin (R (turn h a e)) 0 := by
  have hx : R (turn h a e) = path (R h) a e := funext (turn_risk hc he a)
  have ht : Forced (R (turn h a e)) := by
    rw [hx];exact hf.turn a (by rw [← sq_abs,he,one_pow])
  have hd : |d| < reach := by
    have hh := hf.radius ha hu
    rwa [show a+e*d-a = e*d by ring,abs_mul,he,one_mul] at hh
  have ha' : Center (R (turn h a e)) 0 := by
    rw [Center,turn_risk hc he,(turn_jets hf hc he _ _).1,mul_zero,add_zero,ha.2,mul_zero]
    exact ⟨ha.1,rfl⟩
  refine ⟨ht,ha',ht.close ha'.1 ?_ (by rw [sub_zero];linarith [reach_pos])⟩
  rw [turn_risk hc he]
  exact connectedComponentIn_subset (low (R h)) a hu

end Wits.Gaussian.Local.Low
