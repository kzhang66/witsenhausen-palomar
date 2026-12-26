/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapLiftCover

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {l u t : ℤ} {d : ℝ} {m : ℝ → ℝ} {L : List Entry}

def passing (t : ℤ) (d : ℝ) (m : ℝ → ℝ) :=
  if t = 0 then
    0.22+0.04*d*(12.8-d)+0.0643 < ∫ x in (-5:ℝ)..5, weight d m x
  else ((∫ x in (-5:ℝ)..5, charge (1000 < t) (q t) d x (m x)) + 0.11*q t + 0.0001) <
    if 1000 < t then 1-0.13413 else 1.04*d-0.256-0.0504

theorem approved (ht : 0 ≤ t) (hu : u ≤ 3500) (hd : d ∈ Icc (q l) (q u))
    (hc : Continuous m) (hm : ∀ x, Envelope (d+x) (m x))
    (hh : approve l u t L = true) : passing t d m := by
  simp only [approve,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨hl,_⟩,ha⟩,he⟩ := hh
  have hi := admissible hl ht hd hc hm ha
  rw [show q (-5000) = -5 by norm_num [q]] at hi
  unfold passing
  by_cases h : t = 0
  · simp only [h,if_true,decide_eq_true_eq] at he
    simp only [h,if_true,adverse,functional,intervalIntegral.integral_neg] at hi ⊢
    have h₀ := Int.cast_lt (R:=ℝ) |>.mpr he
    have h₁ : (u:ℝ) ≤ 3500 := by exact_mod_cast hu
    push_cast at h₀
    have h₂ := hd.2
    unfold q at h₂
    have h₃ := mul_nonneg (sub_nonneg.mpr h₂)
      (by linarith only [h₁,h₂] : 0 ≤ 12.8-(u:ℝ)/1000-d)
    unfold sumAmount at hi
    linarith only [h₀,h₃,hi]
  · simp only [h,if_false,adverse,functional] at hi ⊢
    simp only [h,if_false,decide_eq_true_eq] at he
    unfold sumAmount at hi
    by_cases hv : 1000 < t
    · simp only [hv,if_true,decide_eq_true_eq] at he hi ⊢
      have h₀ := Int.cast_lt (R:=ℝ) |>.mpr he
      push_cast at h₀
      unfold q at hi ⊢
      linarith only [h₀,hi]
    · simp only [hv,if_false,decide_eq_true_eq] at he hi ⊢
      have h₀ := Int.cast_lt (R:=ℝ) |>.mpr he
      push_cast at h₀
      unfold q at hd hi ⊢
      linarith only [h₀,hi,hd.1]

end Lift
end Gap

end Wits.Gaussian.V14.Outer
