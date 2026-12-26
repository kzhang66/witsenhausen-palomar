/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterExcessIdentity_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Gap
variable {p : Parameters} {T h : ℝ → ℝ} {c u z x d a : ℝ}

theorem excess_step (ht : Remote.Policy p T h) (hk : p.k^2 = 0.04) (x a : ℝ) :
    T x-a ≤ x-a+Real.sqrt ((x-a)^2+R h a/0.04) := by
  have he := ht.opt x a
  rw [row,row,hk] at he
  have hh : (T x-x)^2 ≤ (x-a)^2+R h a/0.04 := by
    rw [show R h a/0.04 = 25*R h a by ring]
    linarith only [he,R_nn h (T x)]
  linarith only [Real.le_sqrt_of_sq_le hh]

theorem at_stop (h₀ : Lift.Initial p T h c u) (hk : p.k^2 = 0.04)
    (hc : c < z) (hz : T z-u < 0.5) :
    let w := Trace.leftSignal T z
    Opt (p.k^2) (R h) z w ∧ w-u ∈ Ico (0:ℝ) 0.5 ∧
    R h w ≤ 0.22+0.04*max (z-u) 0 := by
  intro w
  have hh := R_cont h₀.continuous (by linarith [p.hs] : 0 ≤ 2*p.σ) h₀.policy.recv
  obtain ⟨ha,hb⟩ := least_trace p.Kpos hh h₀.policy.opt z
  change Opt _ _ _ w at ha
  have hg := sub_nonneg.mpr (ordered p.Kpos hc h₀.first ha)
  have hi : w-u < 0.5 := (sub_le_sub_right (hb _ (h₀.policy.opt z)) u).trans_lt hz
  refine ⟨ha,⟨hg,hi⟩,?_⟩
  have hn := (mul_le_mul_of_nonneg_left (le_max_left (z-u) 0) hg).trans
    (mul_le_mul_of_nonneg_right hi.le (le_max_right _ _))
  linarith only [hn,h₀.competes hk ha,sq_nonneg (w-u)]

theorem limited (ht : Remote.Policy p T h) (hk : p.k^2 = 0.04)
    (ha : u ≤ a) (hr : R h a ≤ 0.22+0.04*max (z-u) 0)
    (hv : x ≤ 49.4)
    (hs : (z = 47 ∧ 43.18 ≤ u ∧ d = 13.6) ∨ (z = 48.5 ∧ 44.4 ≤ u ∧ d = 11.2)) :
    T x-a ≤ d := by
  have he := ht.opt x a
  rw [row,row,hk] at he
  by_contra! hn
  rcases hs with ⟨rfl,hu,rfl⟩|⟨rfl,hu,rfl⟩
  · have hh : max (47-u) 0 ≤ 3.82 := max_le (by linarith) (by norm_num)
    have hv' : x-a ≤ 6.22 := by linarith
    have hi := mul_le_mul_of_nonneg_right hv' (by linarith : 0 ≤ T x-a)
    linarith only [hr,hh,he,R_nn h (T x),hi,sq_nonneg (T x-a-13.6),hn]
  have hh : max (48.5-u) 0 ≤ 4.1 := max_le (by linarith) (by norm_num)
  have hv' : x-a ≤ 5 := by linarith
  have hi := mul_le_mul_of_nonneg_right hv' (by linarith : 0 ≤ T x-a)
  linarith only [hr,hh,he,R_nn h (T x),hi,sq_nonneg (T x-a-11.2),hn]

theorem loss_bound (h₀ : Lift.Initial p T h c u) (hk : p.k^2 = 0.04)
    (hc : c < z) (hz : T z-u < 0.5) (hx : x ∈ Icc z 49.4)
    (hs : (z = 47 ∧ 43.18 ≤ u ∧ d = 13.6) ∨ (z = 48.5 ∧ 44.4 ≤ u ∧ d = 11.2)) :
    extra p h (Trace.leftSignal T z) x ≤ 0.08*d*(x-z) := by
  obtain ⟨ha,hw,hr⟩ := at_stop h₀ hk hc hz
  have hh := (bracket h₀.policy hk hx.1 (Trace.leftSignal T z)).2
  have he : extra p h (Trace.leftSignal T z) z = 0 := by
    rw [extra,minimum_achieved (T:=fun _ => Trace.leftSignal T z) ha,sub_self]
  have hi := limited h₀.policy hk (sub_nonneg.mp hw.1) hr hx.2 hs
  linarith only [he,hh,mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hx.1)]
end Debit

end Wits.Gaussian.V14.Outer
