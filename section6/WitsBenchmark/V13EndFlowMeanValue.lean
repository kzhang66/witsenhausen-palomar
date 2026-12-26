/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowResponse

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11

theorem between {g d : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (d x) x) (a b : ℝ) :
    ∃ w, min a b ≤ w ∧ w ≤ max a b ∧ g b-g a = (b-a)*d w := by
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  rcases lt_trichotomy a b with h|h|h
  · obtain ⟨w,hw,he⟩ := exists_hasDerivAt_eq_slope g d h hc.continuousOn (fun x _ => hd x)
    rw [min_eq_left h.le,max_eq_right h.le]
    exact ⟨w,hw.1.le,hw.2.le,by rw [he,mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')]⟩
  · subst b;exact ⟨a,by simp⟩
  · obtain ⟨w,hw,he⟩ := exists_hasDerivAt_eq_slope g d h hc.continuousOn (fun x _ => hd x)
    rw [min_eq_right h.le,max_eq_left h.le]
    refine ⟨w,hw.1.le,hw.2.le,?_⟩
    rw [show b-a = -(a-b) by ring,he,neg_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')]
    ring

theorem two_changes {G D : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {a s r : ℝ}
    (h₁ : HasDerivAt (fun t => G t (v a)) s a)
    (h₂ : HasDerivAt v r a)
    (hd : ∀ᶠ t in 𝓝 a, ∀ u, HasDerivAt (G t) (D t u) u)
    (hc : ContinuousAt (Function.uncurry D) (a,v a)) :
    HasDerivAt (fun t => G t (v t)) (s + r*D a (v a)) a := by
  have hw (t : ℝ) : ∃ w, min (v a) (v t) ≤ w ∧ w ≤ max (v a) (v t) ∧
      ((∀ u, HasDerivAt (G t) (D t u) u) → G t (v t)-G t (v a) = (v t-v a)*D t w) := by
    by_cases h : ∀ u, HasDerivAt (G t) (D t u) u
    · obtain ⟨w,h₃,h₄,h₅⟩ := between h (v a) (v t)
      exact ⟨w,h₃,h₄,fun _ => h₅⟩
    · exact ⟨v a,min_le_left _ _,le_max_left _ _,fun H => (h H).elim⟩
  choose w hmin hmax he using hw
  have ht := h₂.continuousAt.tendsto
  have hw' : Tendsto w (𝓝 a) (𝓝 (v a)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ _ hmin hmax
    · simpa using (tendsto_const_nhds (x:=v a)).min ht
    · simpa using (tendsto_const_nhds (x:=v a)).max ht
  have hq : Tendsto (fun t => D t (w t)) (𝓝 a) (𝓝 (D a (v a))) :=
    hc.tendsto.comp (tendsto_id.prodMk_nhds hw')
  rw [hasDerivAt_iff_tendsto_slope] at h₁ h₂ ⊢
  refine (h₁.add (h₂.mul (hq.mono_left nhdsWithin_le_nhds))).congr' ?_
  filter_upwards [hd.filter_mono nhdsWithin_le_nhds] with t ht'
  simp only [slope_def_field]
  rw [show G t (v t) = (v t-v a)*D t (w t) + G t (v a) from
    sub_eq_iff_eq_add.mp (he t ht')]
  ring

end Wits.Gaussian.V13.Flow
