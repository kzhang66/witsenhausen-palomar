/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapDisplacement

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap

variable {p : Parameters} {s r u a : ℝ} {T f h : ℝ → ℝ}

theorem force (hp : p.σ = 5) (hk : p.k^2 = 0.04) (ht : Remote.Policy p T h)
    (hs : s ∈ Icc (31.47:ℝ) 32.47) (hr : r ∈ Icc (39.76:ℝ) 40.99)
    (hf : Branch f s r) (ho : ∀ x ∈ Icc s r, Opt (p.k^2) (R h) x (f x))
    (ha : a ∈ Ioo s r) (hc : f a = a)
    (hv : Opt (p.k^2) (R h) r u) (hd : 4.2 ≤ u - f r) (hu : R h u < 0.22) :
    3.25 < u-r ∧ Rows.Thirteen.TailGap p s r (u-f r) := by
  apply displacement hp hk ht hs hr hf ho ha hc hv hd hu
  have hj := (jump hp ht hs hr hf ho hv hd hu).1
  have hh := (hf.difference ha.1.le le_rfl ha.2.le).1
  rw [hc] at hh
  by_contra! hh'
  have h₁ : (u-r)^2 ≤ 2.12^2 := by
    rw [←sq_abs (u-r)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith only [ha.1,hh,hj,hs.1,hr.2],
      by linarith only [hh']⟩) 2
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5.5)
    (by linarith only [hh,hj,hh'] : 5.5 ≤ r-a) 2
  have h₃ := lower_price hk ht hf ho ha hc
  rw [minimum_achieved (T:=fun _ => u) hv,row,hk] at h₃
  linarith only [h₁,h₂,h₃,hu]

end Gap

end Wits.Gaussian.V14.Outer
