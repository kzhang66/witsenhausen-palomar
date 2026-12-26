/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEnvelope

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

theorem weighted_signal (ht : T ∈ p.canonical) (r v : ℝ) :
    Integrable (fun x => T x * piece T r v x) p.source := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hi : Integrable (fun x => T x * W v (T x)) p.source :=
    (Mint _ v).comp_measurable ht.1.sig
  convert (hi.const_mul unitFactor).indicator measurableSet_Iic (s:=Iic r) using 1
  funext x
  by_cases hx : x ∈ Iic r
  · simp only [piece,indicator_of_mem hx,φ,normalize]
    ring
  simp [piece,hx]

theorem retained_first (ht : T ∈ p.canonical) (r v : ℝ) :
    Packet.P p.source (Iic r) T v * Packet.H p.source (Iic r) T v =
    (∫ x, T x*piece T r v x ∂p.source)/tail p r := by
  obtain ⟨ha,hb⟩ := source_halves p r
  letI := cond_isProbabilityMeasure ha
  letI : IsProbabilityMeasure (kept p.source (Iic r) T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hz := Zpos (kept p.source (Iic r) T) v
  have he : Packet.P p.source (Iic r) T v * Packet.H p.source (Iic r) T v =
      mass p.source (Iic r)*unitFactor*M (kept p.source (Iic r) T) v := by
    unfold Packet.P Packet.H post
    rw [density_eq]
    field_simp [hz.ne']
    skip
  have hm : Continuous (fun x => x*W v x) := by unfold W;fun_prop
  have hi : (fun x => T x*piece T r v x) =
      (Iic r).indicator (fun x => unitFactor*(T x*W v (T x))) := by
    funext x
    by_cases hx : x ∈ Iic r
    · simp only [piece,indicator_of_mem hx,φ,normalize]
      ring
    simp [piece,hx]
  rw [he,M,kept,integral_map ht.1.sig.aemeasurable hm.aestronglyMeasurable,
    ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    hi,integral_indicator measurableSet_Iic,integral_const_mul,mass,compl_Iic,tail]
  rw [compl_Iic] at hb
  have h1 := ENNReal.toReal_pos ha (measure_ne_top _ _)
  have h2 := ENNReal.toReal_pos hb (measure_ne_top _ _)
  unfold Measure.real
  field_simp [h1.ne',h2.ne']

def fee (T : ℝ → ℝ) (r v c x : ℝ) := (c-T x)^2 * piece T r v x

theorem fee_int (ht : T ∈ p.canonical) (r v c : ℝ) : Integrable (fee T r v c) p.source := by
  have hs : MemLp T 2 p.source := (memLp_two_iff_integrable_sq ht.1.sig.aestronglyMeasurable).mpr
    (signal_moment p.source_moment.1 ht.1).1
  have hi : Integrable (fun x => (c-T x)^2) p.source :=
    ((memLp_const c).sub hs).integrable_sq
  apply (hi.mul_const unitFactor).mono' (hi.aestronglyMeasurable.mul
    (piece_int ht.1.sig p r v).aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (piece_nn T r v x))]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  by_cases hx : x ∈ Iic r
  · rw [piece,indicator_of_mem hx,φ,normalize]
    exact mul_le_of_le_one_right norm_pos.le (Wle _ _)
  simpa [piece,hx] using norm_pos.le

theorem conditional_jensen (ht : T ∈ p.canonical) (r v c : ℝ) :
    Packet.P p.source (Iic r) T v * (c-Packet.H p.source (Iic r) T v)^2 ≤
      (∫ x, fee T r v c x ∂p.source)/tail p r := by
  let H := Packet.H p.source (Iic r) T v
  let A := c^2-H^2
  let B := 2*(H-c)
  have hi := (piece_int ht.1.sig p r v).const_mul A
  have hj := (weighted_signal ht r v).const_mul B
  have he : (∫ x, A*piece T r v x+B*(T x*piece T r v x) ∂p.source) ≤
      ∫ x, fee T r v c x ∂p.source := by
    apply integral_mono (hi.add hj) (fee_int ht r v c)
    intro x
    rw [Pi.add_apply]
    unfold A B fee
    linarith only [mul_nonneg (sq_nonneg (H-T x)) (piece_nn T r v x)]
  apply le_trans _ (div_le_div_of_nonneg_right he (tpos p _).le)
  rw [integral_add hi hj,integral_const_mul,integral_const_mul,add_div,mul_div_assoc,mul_div_assoc,
    ← prefix_integral ht.1.sig,← retained_first ht]
  unfold A B H
  exact le_of_eq (by ring)

end Wits.Gaussian.V14.Geo
