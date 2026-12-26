/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main82Adaptive

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T : ℝ → ℝ} {x y : ℝ}

/-- Mean of the signal on a branch under the conditional source law. -/
def arcMean (p : Parameters) (S : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ z, S z ∂ProbabilityTheory.cond p.source (Ioo x y)

theorem strict_average {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f g : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ᵐ z ∂μ, f z < g z) :
    (∫ z, f z ∂μ) < ∫ z, g z ∂μ := by
  have hn : 0 ≤ᵐ[μ] g - f := by
    filter_upwards [h] with z hz using sub_nonneg.mpr hz.le
  refine lt_of_le_of_ne (integral_mono_ae hf hg (h.mono fun _ hz => hz.le)) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (hg.sub hf)).mp
    (by simp only [Pi.sub_apply,integral_sub hg hf, he, sub_self])
  obtain ⟨z,hl,hr⟩ := (h.and hz).exists
  exact (sub_pos.mpr hl).ne' hr

theorem arc_strict (ht : T ∈ p.canonical) (hg : ∀ z ∈ Ioo x y, Gentle T z) :
    ∀ z ∈ Ioo x y, T x < T z ∧ T z < leftSignal T y := by
  intro z hz
  have hm := mono_choice p.Kpos (Remote.canonical_policy ht).opt
  have hl := (trace_secant ht hz.1 (fun a ha => hg a ⟨ha.1,ha.2.trans hz.2⟩)).1
  have hr := (trace_secant ht hz.2 (fun a ha => hg a ⟨hz.1.trans ha.1,ha.2⟩)).1
  have hb : leftSignal T z ≤ T z := by
    apply csSup_le ((show (Iio z).Nonempty from nonempty_Iio).image T)
    rintro _ ⟨w,hw,rfl⟩
    exact hm (le_of_lt hw)
  exact ⟨(sub_pos.mp hl).trans_le hb,sub_pos.mp hr⟩

theorem arc_mean_inside (ht : T ∈ p.canonical) (he : S =ᵐ[p.source] T)
    (hxy : x < y) (hg : ∀ z ∈ Ioo x y, Gentle T z) :
    T x < arcMean p S x y ∧ arcMean p S x y < leftSignal T y := by
  have hp : p.source (Ioo x y) ≠ 0 := by
    intro h
    have h' := gaussianReal_absolutelyContinuous' 0 p.Vpos h
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h'
    exact (not_le.mpr (sub_pos.mpr hxy)) h'
  let ν := ProbabilityTheory.cond p.source (Ioo x y)
  letI : IsProbabilityMeasure ν := cond_isProbabilityMeasure hp
  have eh : S =ᵐ[ν] T := he.filter_mono cond_absolutelyContinuous.ae_le
  have h : ∀ᵐ z ∂ν, T x < T z ∧ T z < leftSignal T y := by
    filter_upwards [ae_cond_mem (μ:=p.source) (measurableSet_Ioo (a:=x) (b:=y))] with z hz
    exact arc_strict ht hg z hz
  have hi : Integrable T ν := by
    apply (integrable_const (μ:=ν) (|T x| + |leftSignal T y|)).mono' ht.1.sig.aestronglyMeasurable
    filter_upwards [h] with z hz
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [neg_le_abs (T x),abs_nonneg (leftSignal T y),hz.1],
      by linarith [le_abs_self (leftSignal T y),abs_nonneg (T x),hz.2]⟩
  have h₁ := strict_average (integrable_const (T x)) hi (h.mono fun _ hz => hz.1)
  have h₂ := strict_average hi (integrable_const (leftSignal T y)) (h.mono fun _ hz => hz.2)
  change T x < (∫ z, S z ∂ν) ∧ (∫ z, S z ∂ν) < leftSignal T y
  rw [integral_congr_ae eh]
  simpa only [integral_const,probReal_univ,one_smul] using And.intro h₁ h₂

end Wits.Gaussian.V14.Staircase.Central77
