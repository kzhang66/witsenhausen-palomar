/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingODE
public import WitsBenchmark.PracTraceLength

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

theorem dot_bound (x y z t : ℝ) (h : z^2+t^2=1) :
    x*z+y*t ≤ Real.sqrt (x^2+y^2) := by
  by_cases hn : x*z+y*t ≤ 0
  · exact hn.trans (Real.sqrt_nonneg _)
  apply (Real.le_sqrt (by linarith) (by positivity)).2
  linarith only [sq_nonneg (x*t-y*z),congrArg (fun a => a*(x^2+y^2)) h]

theorem switch_energy (hf : Forced f) (ho : Wits.Opt 0.04 f r u)
    (hb : Center f b) (hu : u ∈ basin f b) (hw : u < b) :
    b-u < reach ∧
    0.35-Real.sqrt ((0.35-f u)^2+(0.08*(u-r)/freq)^2) ≤ f b ∧
    (0.35-f u)*freq*sin (freq*(b-u)) ≤ 0.08*(u-r)*cos (freq*(b-u)) := by
  have he := Wits.stationary ho (hf.diff u).hasDerivAt
  have h₁ : deriv f u = -0.08*(u-r) := by linarith only [he]
  have h₂ := hf.radius hb hu
  rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hw)] at h₂
  obtain ⟨h₃,h₄⟩ := hf.ray u (by norm_num : (1:ℝ)^2=1) (sub_pos.mpr hw).le h₂.le
  simp only [one_mul,add_sub_cancel,h₁,hb.2] at h₃ h₄
  refine ⟨h₂,?_,by linarith only [h₄]⟩
  have h₅ := dot_bound (0.35-f u) (0.08*(u-r)/freq) (cos (freq*(b-u)))
    (sin (freq*(b-u))) (Real.cos_sq_add_sin_sq _)
  have h₆ := mul_le_mul_of_nonneg_left h₅ freq_pos.le
  have h₇ := mul_div_cancel₀ (0.08*(u-r)) freq_pos.ne'
  apply le_of_mul_le_mul_left _ freq_pos
  linarith only [h₃,h₆,congrArg (fun a => a*sin (freq*(b-u))) h₇]

theorem first_cost (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a)
    (hρ : R (p.fit T) a ≤ 0.16) (hl : a ≤ r)
    (hc : ∀ z ∈ Icc a r, CapData (R (p.fit T)) a z)
    (ho : Wits.Opt 0.04 (R (p.fit T)) r u) :
    0.03832*(r-a)^2 ≤ R (p.fit T) u+0.04*(u-r)^2 ∧
    R (p.fit T) u+0.04*(u-r)^2 ≤ 0.16+0.04*(r-a)^2 := by
  have hh := (packet_bill ht ha ⟨le_rfl,hl⟩ ⟨hl,le_rfl⟩ hc).2
  have hs := (hc r ⟨hl,le_rfl⟩).1.1 u
  have h₀ := ho a
  unfold Wits.row at *
  exact ⟨by linarith only [hh,hs],by linarith only [hρ,h₀]⟩

end Wits.Gaussian.V14.Saving
