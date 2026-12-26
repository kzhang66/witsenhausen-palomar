/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoNorm_T
public import WitsBenchmark.V14GeoMix

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}

theorem remaining_growth (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hr : 5.5 ≤ r) (ha : |a| ≤ 11.4) (y : ℝ) :
    let μ := kept p.source (Iic r) T
    Real.sqrt (∫ u, (u-a)^2 ∂μ) ≤
      11.4+(5+Real.sqrt (0.167/0.04))/Real.sqrt (p.source.real (Iic 5.5)) ∧
    |Packet.H p.source (Iic r) T (a+y)-a| ≤ 2*|y|+20 := by
  have hs := ht.1.sig
  letI := cond_isProbabilityMeasure (source_halves p r).1
  let μ := kept p.source (Iic r) T
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  obtain ⟨hi,hn⟩ := conditional_norm ht hk hp hr
  have hv : Integrable (fun u => u) μ :=
    ((memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mpr hi).integrable (by norm_num)
  constructor
  · apply le_trans (Real.sqrt_le_sqrt (prior_bound hv hi a))
    rw [Real.sqrt_sq (by positivity)]
    exact add_le_add ha hn
  have h0 := norm_number hp
  obtain ⟨h1,h2,h3⟩ := posterior_bound hi (a+y)
  have h4 := le_of_sq_le_sq (h1.trans (h2.trans h3)) (by positivity)
  have h5 := abs_add_le (post μ (a+y)-(a+y)) y
  rw [show post μ (a+y)-(a+y)+y = post μ (a+y)-a by ring] at h5
  change |post μ (a+y)-a| ≤ _
  change |post μ (a+y)-(a+y)| ≤ _ at h4
  linarith only [h4,h5,h0,hn,ha,abs_add_le a y]

theorem projected_decay (hl : 0 ≤ l) (hs : 0 ≤ s)
    (he : |y-v|=l+s) : φ (a+v) (a+y) ≤ bell l * exp (-(l*s)) := by
  have h1 := displaced_pdf (a:=a) (add_nonneg hl hs) he.ge
  apply le_trans h1
  rw [bell,bell,normalize,normalize,mul_assoc]
  unfold W
  rw [← exp_add]
  apply mul_le_mul_of_nonneg_left _ norm_pos.le
  rw [exp_le_exp]
  linarith only [sq_nonneg s]

def observation_loss (p : Parameters) (T : ℝ → ℝ) (r a v y : ℝ) :=
    harm (Packet.P p.source (Iic r) T (a+y)) (φ (a+v) (a+y)) *
      (a+v-Packet.H p.source (Iic r) T (a+y))^2

theorem loss_nonnegative (ht : T ∈ p.canonical) (r a v y : ℝ) :
    0 ≤ observation_loss p T r a v y :=
  mul_nonneg (sum_harm ((density_data ht r).2 (a+y)) (phi_pos _ _).le).1 (sq_nonneg _)

theorem tail_point (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hr : 5.5 ≤ r) (ha : |a| ≤ 11.4) (hv : v ∈ Icc (6.19:ℝ) 7.4)
    (hy : |y| ≤ 14+s) (hl : 0 ≤ l) (hs : 0 ≤ s) (he : |y-v|=l+s) :
    observation_loss p T r a v y ≤ bell l * ((60+2*s)^2*exp (-(l*s))) := by
  have hb := (remaining_growth ht hk hp hr ha y).2
  have h1 := (sum_harm ((density_data ht r).2 (a+y)) (phi_pos (a+v) (a+y)).le).2
  have h2 := h1.trans (projected_decay hl hs he)
  have h3 : |a+v-Packet.H p.source (Iic r) T (a+y)| ≤ 60+2*s := by
    rw [abs_le]
    constructor <;> linarith [hv.1,hv.2,(abs_le.mp hb).1,(abs_le.mp hb).2]
  unfold observation_loss
  rw [← sq_abs,mul_comm _ (exp _),← mul_assoc]
  exact mul_le_mul h2 (pow_le_pow_left₀ (abs_nonneg _) h3 _) (sq_nonneg _)
    (mul_nonneg (phi_pos 0 _).le (exp_pos _).le)

end Wits.Gaussian.V14.Geo
