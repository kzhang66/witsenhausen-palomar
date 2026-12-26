/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferRow
public import WitsBenchmark.V13ActTriangle_T_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {f q v : ι → ℝ} {V W F M b : ℝ} {t p r : Ω → ℝ}

theorem packet_error (hf : ∀ i, 0 < f i) (hF : 0 < F) (hM : 0 < M)
    (hv : 0 ≤ V) (hw : 0 ≤ W) (hb : Fine.size V W ≤ Fine.rad b)
    (hs : (∑ i, f i * v i^2) ≤ V^2) (hr : (∑ i, q i^2 / f i) ≤ 0.16/F)
    (ht : MemLp t 2 ν) (hp : MemLp p 2 ν) (hi : MemLp r 2 ν)
    (hc : ∀ᵐ x ∂ν, |p x-r x| ≤ 1.2e-7)
    (hu : M*(∫ x, (t x - (p x+∑ i, q i * v i))^2 ∂ν) ≤ W^2) :
    sqrt (∫ x, (t x-r x)^2 ∂ν) ≤ packetError b F M := by
  let l := ∑ i, q i * v i
  let u := fun x => p x+l
  have hL : MemLp u 2 ν := hp.add (memLp_const l)
  have h₁ : sqrt (∫ x, (t x-u x)^2 ∂ν) ≤ sqrt (1/M)*W := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1/M),div_mul_eq_mul_div,one_mul,
      le_div_iff₀ hM,mul_comm]
    exact hu
  have h₂ : sqrt (∫ x, (u x-p x)^2 ∂ν) ≤ sqrt (0.16/F)*V := by
    simpa [u,l,Real.sqrt_sq_eq_abs] using weighted_row hf hF hv hs hr
  have h₃ : sqrt (∫ x, (p x-r x)^2 ∂ν) ≤ 1.2e-7 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    have h : Integrable (fun x => (p x-r x)^2) ν :=
      (memLp_two_iff_integrable_sq (hp.sub hi).aestronglyMeasurable).mp (hp.sub hi)
    refine le_trans (integral_mono_ae h (integrable_const ((1.2e-7:ℝ)^2)) ?_) (by simp)
    filter_upwards [hc] with x hx
    simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h₄ := V13.Tail.rms_triangle (f:=t) (g:=u) (h:=r) (ht.sub hL) (hL.sub hi)
  have h₅ := V13.Tail.rms_triangle (f:=u) (g:=p) (h:=r) (hL.sub hp) (hp.sub hi)
  unfold packetError
  linarith only [h₁,h₂,h₃,h₄,h₅,pair_radius hF hM hb]

end Wits.Gaussian.V14.InlineTransfer
