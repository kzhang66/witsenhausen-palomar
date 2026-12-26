/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracFarDone
public import WitsBenchmark.PracTraceShift_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

namespace Near
open TableBound
variable {q L θ' ζ c M : ℝ}

theorem displacement (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a) (hr : R (p.fit T) a ≤ 0.22)
    (hx : 0 ≤ x) (ho : Opt 0.04 (R (p.fit T)) (a+x) (a+e)) :
    0 ≤ e ∧ R (p.fit T) (a+e) ≤ R (p.fit T) a + 0.04*e*(2*x-e) ∧
    deriv (R (p.fit T)) (a+e) = 0.08*(x-e) := by
  refine ⟨?_,?_,root_opt (actual ht) ho⟩
  · rcases hx.eq_or_lt with h|h
    · subst x
      rw [add_zero] at ho
      have hm := start_analytic ht ha hr (x:=0) ⟨le_rfl,by norm_num⟩
      have h₀ := hm.2.2.2.2.2 (a+e) (by rwa [add_zero])
      linarith only [h₀.1]
    · linarith only [ordered (by norm_num : (0:ℝ)<0.04) (by linarith : a < a+x) (basic_center ht ha) ho]
  · have hb := ho a
    unfold row at hb
    linarith only [hb]

theorem combined (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a) (hr : R (p.fit T) a ≤ 0.22)
    (hx : 0 ≤ x) (ho : Opt 0.04 (R (p.fit T)) (a+x) (a+e))
    (hm : m ∈ Icc (0:ℝ) 1) (he : 0 < e) (hk : k = (1-m)/e) :
    m * deriv (R (p.fit T)) (a+e) + k * R (p.fit T) (a+e) ≤
       0.08*(x-e*(m+(1-m)/2)) + k * R (p.fit T) a := by
  obtain ⟨_,hv,hd⟩ := displacement ht ha hr hx ho
  have hke : k*e = 1-m := (eq_div_iff he.ne').mp hk
  have hn : 0 ≤ k := hk ▸ div_nonneg (sub_nonneg.mpr hm.2) he.le
  rw [hd]
  linarith only [mul_le_mul_of_nonneg_left hv hn,congrArg (·*x) hke,congrArg (·*e) hke]

theorem comparison_costs (hx : x ∈ Icc (0:ℝ) 1.2) :
    0.22+0.04*x^2 ≤ 0.22+0.04*1.2^2 ∧ 0.22+0.04*1.2^2 < (0.35:ℝ) ∧
    0.22+0.04*1.2^2 < 0.036*(4-x)^2 ∧ 0.22+0.04*1.2^2 < 0.16+0.033*(3.55-x)^2 := by
  rcases hx with ⟨h₁,h₂⟩
  refine ⟨?_,by norm_num,?_,?_⟩ <;> nlinarith [sq_nonneg (x-1.2)]

end Near
end Wits.Gaussian.V14.Saving
