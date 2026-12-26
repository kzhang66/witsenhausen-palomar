/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapLiftLive
public import WitsBenchmark.V14OuterGapCrossExit

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {p : Parameters} {T h : ℝ → ℝ} {r u v x : ℝ}

theorem Initial.force (h₀ : Initial p T h r u) (hk : p.k^2 = 0.04)
    (hv : Opt (p.k^2) (R h) x v) :
    deriv (R h) (u+(v-u))/2 = 0.04*((x-r)-(u-r)-(v-u)) := by
  have hf := (risk_derivative h₀.continuous (by linarith [p.hs] : 0 ≤ 2*p.σ)
      h₀.policy.recv v).differentiableAt
  have hh := stationary hv hf.hasDerivAt
  rw [hk] at hh
  rw [add_sub_cancel]
  linarith only [hh]

theorem Initial.competes (h₀ : Initial p T h r u) (hk : p.k^2 = 0.04)
    (hv : Opt (p.k^2) (R h) x v) :
    R h v < 0.22+0.04*(v-u)*(2*((x-r)-(u-r))-(v-u)) := by
  have he := hv u
  rw [row,row,hk] at he
  linarith only [h₀.trace,he]

theorem Initial.avoid (h₀ : Initial p T h r u) (hk : p.k^2 = 0.04)
    (hD : 3.25 ≤ u-r) (hx : x ≤ 49.4) (hv : Opt (p.k^2) (R h) x v) :
    v-u < 0.5 ∨ 3.5 < v-u := by
  have hs : x-r ≤ 9.65 := by linarith only [hx,h₀.cut]
  by_contra! he
  rcases le_total (v-u) 1 with hl|hl
  · linarith only [hs,hD,h₀.derivative (d:=v-u) ⟨he.1,hl⟩,h₀.force hk hv]
  · have hh := h₀.separated (d:=v-u) ⟨hl,he.2⟩
    rw [add_sub_cancel] at hh
    linarith only [hh,h₀.competes hk hv,
      mul_le_mul_of_nonneg_left (sub_le_sub hs hD) (by linarith only [hl] : 0 ≤ v-u)]

theorem Initial.past (h₀ : Initial p T h r u) (hk : p.k^2 = 0.04)
    (hv : Opt (p.k^2) (R h) x v) (hd : 3.5 ≤ v-u) : u < x := by
  by_contra! hh
  linarith only [h₀.competes hk hv,R_nn h v,mul_nonpos_of_nonneg_of_nonpos
    (by linarith only [hd] : 0 ≤ v-u) (sub_nonpos.mpr hh),
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.5) hd 2]

end Lift
end Gap

end Wits.Gaussian.V14.Outer
