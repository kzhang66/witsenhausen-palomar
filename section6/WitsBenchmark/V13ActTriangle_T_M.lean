/- Part of the Lean 4.36 version of the v14 development. -/
module
public import Wits.V11SwapAverage
public import Wits.BoxConclusions

@[expose] public section

/-! ### V13ActTriangle_T -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13
open Dual Parameters Search V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B g F : ℝ → ℝ} {I : Set ℝ}

namespace Tail
open Observe
variable {d h : ℝ → ℝ}
theorem norm_any {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (h : MemLp f 2 μ) : ‖h.toLp _‖^2 = ∫ x, f x^2 ∂μ := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx,pow_two]
  exact RCLike.inner_apply _ _

theorem rms_triangle {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g h : Ω → ℝ}
    (hf : MemLp (fun x => f x-g x) 2 μ) (hg : MemLp (fun x => g x-h x) 2 μ) :
    Real.sqrt (∫ x, (f x-h x)^2 ∂μ) ≤ Real.sqrt (∫ x, (f x-g x)^2 ∂μ) +
      Real.sqrt (∫ x, (g x-h x)^2 ∂μ) := by
  have ht := norm_any (hf.add hg)
  simp only [Pi.add_apply, sub_add_sub_cancel] at ht
  rw [←ht,←norm_any hf,←norm_any hg,MemLp.toLp_add,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  exact norm_add_le _ _



end Tail

end Wits.Gaussian.V13
end
end

/-! ### V14Risk_T -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Trace Packet
variable {p : Parameters} {T : ℝ → ℝ} {g u z z₀ p₀ A F w r : ℝ}

theorem switch_order (ht : Trace.pair p T) (ho : Opt (p.k^2) (R (p.fit T)) r u)
    (hgap : g ≤ u-leftSignal T r) :
    (∀ x < r, T x ≤ u-g) ∧ (∀ x > r, u ≤ T x) := by
  have hm := mono_choice p.Kpos (fun x => (ht.2.2.2 x).1)
  have hb : BddAbove (T '' Iio r) := ⟨T r,by rintro _ ⟨x,hx,rfl⟩; exact hm (le_of_lt hx)⟩
  refine ⟨?_,fun x hx => ordered p.Kpos hx ho (ht.2.2.2 x).1⟩
  intro x hx
  have h : T x ≤ leftSignal T r := le_csSup hb (mem_image_of_mem T hx)
  linarith only [h,hgap]

theorem lemma_E14 (ht : Trace.pair p T) (ho : Opt (p.k^2) (R (p.fit T)) r u)
    (hg : 0 < g) (hgap : g ≤ u-leftSignal T r) :
    (∀ z < 0, barrier (Trace.F p.source (Iic r) T u z) (-z) ≤ max (u-p.fit T (u+z)) 0) ∧
    (∀ z₀ p₀ : ℝ, -5 ≤ z₀ → z₀ < 0 → 0 ≤ p₀ →
       g*p₀ ≤ Trace.U p.source (Iic r) T u z₀ →
       (∫ z in Icc (-5:ℝ) z₀, φ 0 z *
        barrier (g*p₀/(p₀+Real.exp (g*(z-z₀)))) (-z) ^ 2) ≤ R (p.fit T) u) := by
  obtain ⟨hl,hr⟩ := switch_order ht ho hgap
  exact Trace.lemma_S4_5 p ht.1.sig (signal_moment p.source_moment.1 ht.1).1 hg hl hr

theorem trial_fails (ht : Trace.pair p T) (ho : Opt (p.k^2) (R (p.fit T)) r u)
    (hg : 0 < g) (hgap : g ≤ u-leftSignal T r)
    (hz : z₀ ∈ Icc (-3.5:ℝ) (-0.8)) (hp : 0 ≤ p₀)
    {V : ℝ} (hv : R (p.fit T) u ≤ V) (htest : V < Trace.lower g p₀ z₀) :
    Trace.U p.source (Iic r) T u z₀ < g*p₀ := by
  by_contra! h
  exact (not_le.mpr htest) (((lemma_E14 ht ho hg hgap).2 z₀ p₀
    (by linarith [hz.1]) (by linarith [hz.2]) hp h).trans hv)

end Wits.Gaussian.V14
end
end
