/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCoreProjection

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference V13.FixedPath ClassicalBounds Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {θ x a b u c : ℝ} {v : Fin 14 → ℝ} {T : ℝ → ℝ}

theorem light_mass (ha : -40.9 ≤ a) (hb : b ≤ 40.9) (hw : b-a = 0.45) :
    9e-17 ≤ classical.source.real (Icc a b) := by
  have hd : dens classical 40.9 ∈ Icc 2e-16 1 := by
    apply density_window 33 0.4562 0.4562 <;>
      norm_num [lowExp,highExp,Finset.sum_range_succ,Nat.factorial]
  have hi : Integrable ((Icc a b).indicator (fun _ => (1:ℝ))) classical.source :=
    (integrable_const _).indicator measurableSet_Icc
  obtain ⟨hf,he⟩ := Gain.to_density (p:=classical) hi
  have h : (fun x => dens classical x * (Icc a b).indicator (fun _ => (1:ℝ)) x) =
      (Icc a b).indicator (dens classical) := by
    funext y;by_cases hy : y ∈ Icc a b <;> simp [hy]
  rw [h] at hf he
  rw [integral_indicator measurableSet_Icc,integral_indicator measurableSet_Icc,
    setIntegral_const,smul_eq_mul,mul_one] at he
  rw [←he]
  have hk : IntegrableOn (fun _ => (2e-16:ℝ)) (Icc a b) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  refine le_trans ?_ (setIntegral_mono_on hk ((integrable_indicator_iff measurableSet_Icc).mp hf)
    measurableSet_Icc ?_)
  · rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc,hw];norm_num
  intro y hy
  exact lower_density hd.1 (abs_le.mpr ⟨ha.trans hy.1,hy.2.trans hb⟩)

theorem tip_probe (ht : T ∈ classical.canonical)
    (h : trimmed T θ v ≤ 1.30e-10) (ha : -40.9 ≤ a) (hb : b ≤ 40.9) (hw : b-a = 0.45) :
    ∃ x ∈ Icc a b, |err T θ v x| < 0.014 := by
  have hs : Icc a b ⊆ kept := Icc_subset_Icc (by linarith only [ha]) (by linarith only [hb])
  have hi : Integrable (fun x => err T θ v x ^ 2) classical.source :=
    (Arc.residual_regular ht θ v (Arc.index_meas _ _ _)).2
  by_contra! hn
  have h₀ : IntegrableOn (fun _ => (0.014:ℝ)^2) (Icc a b) classical.source :=
    (integrable_const _).integrableOn
  have h₁ := setIntegral_mono_on h₀ hi.integrableOn measurableSet_Icc
    (fun y hy => by simpa only [sq_abs] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.014) (hn y hy) 2)
  have h₂ := integral_mono_measure (Measure.restrict_mono hs (le_refl classical.source))
    (Eventually.of_forall fun y => sq_nonneg _) hi.integrableOn
  rw [setIntegral_const,smul_eq_mul] at h₁
  unfold trimmed at h
  linarith only [h₁,h₂,(Real.sqrt_le_iff.mp h).2,light_mass ha hb hw]

/-- A local description of the incoming trace and the separated
    alternatives. No numerical range for the trace is included. -/
structure Seed (T : ℝ → ℝ) (c u : ℝ) : Prop where
  lower : ∀ y ∈ Ioo c 49.4, u ≤ T y
  close : ∀ y ∈ Ioo c (c+0.5), T y ≤ u+0.037
  gap : ∀ y ∈ Ioo c 49.4, T y ≤ u+0.50 ∨ u+5.50 < T y
  early : ∀ y ∈ Ioo c 48.5, T y ≤ u+0.50

theorem Seed.initialize (h : Seed T c u) (hc : c ∈ Icc (40.36966:ℝ) 40.37367)
    (hx : x ∈ Icc (40.38:ℝ) 40.83) (hy : T x ∈ Icc (44.536:ℝ) 44.654) :
    Start T c u := by
  have hu : c < x := by linarith only [hx.1,hc.2]
  have hl := h.lower x ⟨hu,by linarith only [hx.2]⟩
  have hh := h.close x ⟨hu,by linarith only [hc.1,hx.2]⟩
  exact ⟨⟨by linarith only [hc.1],by linarith only [hc.2]⟩,
    ⟨by linarith only [hy.1,hh],by linarith only [hy.2,hl]⟩,h.lower,h.gap,h.early⟩

end Wits.Gaussian.V14.Inward.Reach
