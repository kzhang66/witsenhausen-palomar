/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingCharge
public import WitsBenchmark.V14SavingLeft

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

theorem scale_harm (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    harm a (d*b) = d * harm (a/d) b := by
  unfold harm
  field_simp

theorem comparison_point {B : Set ℝ} (ha : μ B ≠ 0) (hb : μ Bᶜ ≠ 0)
    (hs : Measurable T) (hh : g ≤ u-H μ B T (u+z))
    (ht : 0 < t) (hl : 0 < l) (hg : 0 < g) (h : ℝ → ℝ) :
    harm (Packet.P μ B T (u+z)) (φ (u+t) (u+z)) * (u+t-H μ B T (u+z))^2 ≤
      Packet.excess μ B T h (u+z) + l*((u-h (u+z))^2*φ u (u+z)) +
      φ 0 z*charge (U μ B T u) g l t z := by
  have hx := P_pos ha hb hs (u+z)
  have hd := phi_pos 0 z
  have hr : 0 < ratio t z := Real.exp_pos _
  have h₁ := square _ _ (H μ B T (u+z)) u (h (u+z)) hx (mul_pos hd hl).le
  have h₂ := bill_bound (div_pos hx hd) hr hl ht.le hg hh
  have h₃ := mul_le_mul_of_nonneg_left h₂ hd.le
  have h₄ := mul_nonneg (add_pos hx (mul_pos hd hl)).le
    (sq_nonneg (h (u+z) - mean (Packet.P μ B T (u+z)) (φ 0 z*l) (H μ B T (u+z)) u))
  rw [scale_harm hx hl hd] at h₁
  rw [phi_step,scale_harm hx hr hd,phi_shift]
  unfold charge U prob Packet.excess
  linarith only [h₁,h₃,h₄]

theorem trial_int {B : Set ℝ} (ha : μ B ≠ 0) (hb : μ Bᶜ ≠ 0)
    (hs : Measurable T) (hx : Integrable (fun x => x^2) μ)
    (hi : Integrable (fun x => T x ^ 2) μ) (v : ℝ) :
    Integrable (fun y => harm (Packet.P μ B T y) (φ v y)*(v-H μ B T y)^2) := by
  obtain ⟨C,hc,hg⟩ := mix_growth ha hb hs hi v
  have hf := mix_cont ha hb hs v
  have ht := translated_int v hf.measurable (R_integrable hf hc hg v)
  letI := cond_isProbabilityMeasure ha
  have hd := moment_policy (cond_integrable ha hx) hs (cond_integrable ha hi) hf hc hg
  apply ((excess_int ha hd).add ht).congr
  filter_upwards with y
  simp only [Pi.add_apply]
  rw [mul_comm ((v-mix μ B T v y)^2)]
  have he := square _ _ (H μ B T y) v (mix μ B T v y) (P_pos ha hb hs y) (phi_pos v y).le
  simpa [Packet.mix,Packet.excess,φ] using he

end Wits.Gaussian.V14.Saving
