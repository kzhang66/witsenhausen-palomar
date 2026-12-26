/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCoreWindowIdentity

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Link
open Parameters Search Reference V13 V13.FixedPath V13.Flow
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}

open Rule
variable {θ : ℝ} {v : Fin 14 → ℝ} {U₀ : Fin 13 → ℝ → ℝ}
def mass := classical.source.real coreD

theorem positive_mass : 0 < mass := ENNReal.toReal_pos core_pos (measure_ne_top _ _)

theorem restricted (F : ℝ → ℝ) :
    (∫ x in coreD, F x ∂classical.source) = mass * ∫ x, F x ∂coreLaw := by
  have hn : (classical.source coreD).toReal ≠ 0 := positive_mass.ne'
  rw [coreLaw,ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,
    smul_eq_mul,mass,Measure.real,←mul_assoc,mul_inv_cancel₀ hn,one_mul]

def represents (θ : ℝ) (v : Fin 14 → ℝ) (U₀ : Fin 13 → ℝ → ℝ) (T : ℝ → ℝ) :=
  ∀ f : ℝ → ℝ → ℝ, Integrable (fun x => f x (T x)) classical.source →
    whole θ v (fun i x => f x (U₀ i x)) = mass * ∫ x, f x (T x) ∂coreLaw

theorem represents_anchor :
    represents pinned 0 (onPath pinned 0 anchorSignal 0) anchorSignal := by
  intro f hf
  rw [←restricted]
  refine whole_ae hf (fun i x hx => ?_)
  simp only [onPath,zero_mul,add_zero,raised,lifted,Pi.zero_apply,mul_zero,
    Finset.sum_const_zero,policy_agree i hx]

theorem represents_final (he : ends θ v) (T : ℝ → ℝ) :
    represents θ v (onPath θ v T 1) T := by
  intro f hf
  rw [←restricted]
  simp only [onPath,one_mul,add_sub_cancel]
  exact whole_rule he hf

theorem posterior_formula (hm : Measurable T) (hr : represents θ v U₀ T) (y : ℝ) :
    whole θ v (fun i x => U₀ i x * gauss (y-U₀ i x)) /
      whole θ v (fun i x => gauss (y-U₀ i x)) = post (coreLaw.map T) y := by
  haveI := (Measure.isProbabilityMeasure_map_iff (μ:=classical.source) hm.aemeasurable).mpr inferInstance
  have hm' : Measurable (fun u => u * Gaussian.W y u) := (continuous_id.mul (Wcont y)).measurable
  have hb : Integrable (fun x => T x * Gaussian.W y (T x)) classical.source :=
    (integrable_map_measure hm'.aestronglyMeasurable hm.aemeasurable).mp (Mint _ _)
  have hz : Integrable (fun x => Gaussian.W y (T x)) classical.source :=
    (integrable_map_measure (Wcont y).aestronglyMeasurable hm.aemeasurable).mp (Zint _ _)
  simp_rw [gauss_eq,normalize,mul_left_comm _ unitFactor]
  have hn := hr (fun _ u => unitFactor * (u*Gaussian.W y u)) (hb.const_mul unitFactor)
  have hd := hr (fun _ u => unitFactor * Gaussian.W y u) (hz.const_mul unitFactor)
  rw [hn,hd,integral_const_mul,integral_const_mul,post,M,Z,
    integral_map hm.aemeasurable hm'.aestronglyMeasurable,
    integral_map hm.aemeasurable (Wcont y).aestronglyMeasurable]
  rw [mul_div_mul_left _ _ positive_mass.ne',mul_div_mul_left _ _ norm_pos.ne']

end Wits.Gaussian.V14.Link
