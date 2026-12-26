/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoTailBound

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

theorem retained_mass (hp : p.σ=5) (hr : 11.2 ≤ r) : 0.95 < p.source.real (Iic r) := by
  have h1 : unitFactor ≤ 0.4 := by
    have hu := TableBound.normal_box.2
    norm_num only [TableBound.prec,TableBound.cHigh] at hu
    linarith
  have h2 : 7 ≤ exp (11.2^2/50) := by
    have hh := pow_le_pow_left₀ (by norm_num)
      (Real.add_one_le_exp (11.2^2/50/40)) 40
    rw [← exp_nat_mul,show ((40:ℕ):ℝ)*(11.2^2/50/40)=11.2^2/50 by norm_num] at hh
    exact le_trans (by norm_num) hh
  have h3 := strict_revenue hp 11.2
  have h4 : dens p 11.2 ≤ 0.012 := by
    rw [Numbers.source_density hp,div_le_iff₀ (exp_pos _)]
    linarith only [h1,h2]
  have h5 : tail p r ≤ tail p 11.2 := measureReal_mono (Ioi_subset_Ioi hr)
  rw [← compl_Ioi,measureReal_compl measurableSet_Ioi,probReal_univ]
  change 0.95 < 1-tail p r
  linarith only [h3,h4,h5]

theorem remaining_growth (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hr : 5.5 ≤ r) (ha : |a| ≤ 41) (y : ℝ) :
    let μ := kept p.source (Iic r) T
    Real.sqrt (∫ u, (u-a)^2 ∂μ) < 50 ∧
    |Packet.H p.source (Iic r) T (a+y)-a| ≤ 2*|y| + 50 := by
  have hs := ht.1.sig
  letI := cond_isProbabilityMeasure (source_halves p r).1
  let μ := kept p.source (Iic r) T
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  obtain ⟨hi,hn⟩ := conditional_norm ht hk hp hr
  have hv : Integrable (fun u => u) μ :=
    ((memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mpr hi).integrable (by norm_num)
  constructor
  · apply lt_of_le_of_lt (Real.sqrt_le_sqrt (prior_bound hv hi a))
    rw [Real.sqrt_sq (by positivity)]
    linarith only [norm_number hp,ha,hn]
  have h0 := norm_number hp
  obtain ⟨h1,h2,h3⟩ := posterior_bound hi (a+y)
  have h4 := le_of_sq_le_sq (h1.trans (h2.trans h3)) (by positivity)
  have h5 := abs_add_le (post μ (a+y)-(a+y)) y
  rw [show post μ (a+y)-(a+y)+y = post μ (a+y)-a by ring] at h5
  change |post μ (a+y)-a| ≤ _
  change |post μ (a+y)-(a+y)| ≤ _ at h4
  linarith only [h4,h5,h0,hn,ha,abs_add_le a y]

theorem tail_point (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hr : 5.5 ≤ r) (ha : |a| ≤ 41) (hv : v ∈ Icc (5:ℝ) 10)
    (hy : |y| ≤ 18+s) (hl : 0 ≤ l) (hs : 0 ≤ s) (he : |y-v|=l+s) :
    observation_loss p T r a v y ≤ bell l * ((120+2*s)^2*exp (-(l*s))) := by
  have hb := (remaining_growth ht hk hp hr ha y).2
  have h1 := (sum_harm ((density_data ht r).2 (a+y)) (phi_pos (a+v) (a+y)).le).2
  have h2 := h1.trans (projected_decay hl hs he)
  have h3 : |a+v-Packet.H p.source (Iic r) T (a+y)| ≤ 120+2*s := by
    rw [abs_le]
    constructor <;> linarith [hv.1,hv.2,(abs_le.mp hb).1,(abs_le.mp hb).2]
  unfold observation_loss
  rw [← sq_abs,mul_comm _ (exp _),← mul_assoc]
  exact mul_le_mul h2 (pow_le_pow_left₀ (abs_nonneg _) h3 _) (sq_nonneg _)
    (mul_nonneg (phi_pos 0 _).le (exp_pos _).le)

end Wits.Gaussian.V14.Geo.OuterTrial
