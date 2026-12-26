/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapPrice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap

variable {p : Parameters} {s r v a : ℝ} {T f h : ℝ → ℝ}

theorem displacement (hp : p.σ = 5) (hk : p.k^2 = 0.04) (ht : Remote.Policy p T h)
    (hs : s ∈ Icc (31.47:ℝ) 32.47) (hr : r ∈ Icc (39.76:ℝ) 40.99)
    (hf : Branch f s r) (ho : ∀ x ∈ Icc s r, Opt (p.k^2) (R h) x (f x))
    (ha : a ∈ Ioo s r) (hc : f a = a)
    (hv : Opt (p.k^2) (R h) r v) (hd : 4.2 ≤ v - f r) (hu : R h v < 0.22)
    (hl : 1.9 ≤ v-r) :
    3.25 < v-r ∧ Rows.Thirteen.TailGap p s r (v-f r) := by
  have hj := jump hp ht hs hr hf ho hv hd hu
  refine ⟨price _ _ (minimum (p.k^2) (R h) r) hl hj.1 ?_ ?_,hj⟩
  · have hh := hf.difference ha.1.le le_rfl ha.2.le
    rw [hc] at hh
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith only [hh.2,ha.2]) (by linarith only [hh.1] :
        v-f r-(v-r) ≤ r-a) 2) (by norm_num)) (lower_price hk ht hf ho ha hc)
  · rw [minimum_achieved (T:=fun _ => v) hv,row,hk];linarith only [hu]

theorem competition (hk : p.k^2 = 0.04) (ht : Remote.Policy p T h)
    (hu : R h v < 0.22) (r t : ℝ) :
    R h (T (r+t)) < 0.22+0.04*(T (r+t)-v)*(2*(t-(v-r))-(T (r+t)-v)) := by
  have hh := ht.opt (r+t) v
  rw [row,row,hk] at hh
  linarith only [hu,hh]

end Gap

end Wits.Gaussian.V14.Outer
