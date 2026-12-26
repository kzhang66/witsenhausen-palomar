/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterExcess
public import WitsBenchmark.V14OuterArc_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

variable {p : Parameters} {r v a b u g : ℝ} {f : ℝ → ℝ}

def intervalMean (p : Parameters) (f : ℝ → ℝ) (r v : ℝ) :=
  (∫ x in Ioc r v, f x ∂p.source) / p.source.real (Ioc r v)

theorem mean_lower (hv : r < v) (hi : IntegrableOn f (Ioc r v) p.source)
    (hl : ∀ᵐ x ∂p.source.restrict (Ioc r v), a ≤ f x) :
    a ≤ intervalMean p f r v := by
  have hh := integral_mono_ae (integrable_const a) hi hl
  rw [setIntegral_const,smul_eq_mul,mul_comm] at hh
  exact (le_div_iff₀ (interval_mass_pos p hv)).mpr hh

theorem mean_upper (hp : p.σ = 5) (hr : 0 < r) (hv : r < v)
    (hi : IntegrableOn f (Ioc r v) p.source)
    (hu : ∀ᵐ x ∂p.source.restrict (Ioc r v), f x ≤ b + 0.042*(x-r)) :
    intervalMean p f r v ≤ b + 0.042*(25/r) := by
  have h₀ := (excess_integrable p r v).const_mul (0.042:ℝ)
  have hh := integral_mono_ae hi ((integrable_const b).add h₀) hu
  simp only [Pi.add_apply] at hh
  rw [integral_add (integrable_const _) h₀,integral_const_mul,setIntegral_const,smul_eq_mul] at hh
  apply (div_le_iff₀ (interval_mass_pos p hv)).mpr
  linarith only [hh,gaussian_excess hp hr hv.le]

structure Incident (p : Parameters) (r a b g : ℝ) : Prop where
  profile : ∃ f : ℝ → ℝ, ∃ u v : ℝ, u < r ∧ r < v ∧ r-u ≤ 8.35 ∧
    IntegrableOn f (Ioc u r) p.source ∧ IntegrableOn f (Ioc r v) p.source ∧
    (∀ᵐ x ∂p.source.restrict (Ioc u r), a-0.042*(r-x) ≤ f x) ∧
    (∀ᵐ x ∂p.source.restrict (Ioc r v), b ≤ f x ∧ f x ≤ b+0.042*(x-r)) ∧
    g ≤ intervalMean p f r v-intervalMean p f u r ∧ intervalMean p f r v-r ≤ 4.15

theorem Incident.gap (h : Incident p r a b g) (hp : p.σ = 5) (hr : 0 < r) :
    g-0.042*(8.35+25/r) ≤ b-a ∧ b ≤ r+4.15 := by
  obtain ⟨f,u,v,hu,hv,hm,hi,hj,hl,hh,hg,hb⟩ := h.profile
  have h₀ : a-0.042*8.35 ≤ intervalMean p f u r := by
    refine mean_lower hu hi ?_
    filter_upwards [hl,ae_restrict_mem measurableSet_Ioc] with x hx hy
    linarith only [hm,hx,hy.1]
  have h₁ := mean_upper hp hr hv hj (hh.mono (fun _ ht => ht.2))
  have h₂ := mean_lower hv hj (hh.mono (fun _ ht => ht.1))
  constructor <;> linarith only [h₀,h₁,h₂,hg,hb]

theorem Incident.gap12 (h : Incident p r a b 7.18) (hp : p.σ = 5) (hr : 23.5 ≤ r) :
    6.78 < b-a ∧ b ≤ r+4.15 := by
  have hh := h.gap hp (by linarith)
  exact ⟨lt_of_lt_of_le (branch12 hr le_rfl le_rfl) hh.1,hh.2⟩

theorem Incident.gap13 (h : Incident p r a b 7.84) (hp : p.σ = 5) (hr : 31.47 ≤ r) :
    7.40 < b-a ∧ b ≤ r+4.15 := by
  have hh := h.gap hp (by linarith)
  exact ⟨lt_of_lt_of_le (branch13 hr le_rfl le_rfl) hh.1,hh.2⟩

end Wits.Gaussian.V14.Outer
