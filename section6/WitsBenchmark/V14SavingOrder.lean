/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingRatio
public import WitsBenchmark.V14SavingIntegrate

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

open Central

theorem saving_source (hf : ∀ x, 0 ≤ f x) (hc : Measurable f) (hm : Measurable T)
    (ht : ∀ x, Wits.Opt 0.04 f x (T x)) (p : Parameters) (r u a : ℝ) :
    Integrable (fun x => A f T r u (x-a)) p.source := by
  have h₁ := (centered_integral p.source_moment.1 (u-r+a)).1
  have hi : Integrable (fun x => f u+0.04*(u-r+a-x)^2) p.source :=
    (integrable_const _).add (h₁.const_mul _)
  apply hi.mono'
  · apply Measurable.aestronglyMeasurable
    unfold A Wits.row
    fun_prop
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (nonnegative ht _ _ _)]
  unfold A Wits.row
  linarith only [hf (T (r+(x-a))),sq_nonneg (T (r+(x-a))-(r+(x-a)))]

theorem mean_source (p : Parameters) (r : ℝ) :
    Integrable (fun x => x-r) p.source := by
  have hm : Integrable (fun x => x) p.source :=
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    p.source_moment.1).integrable (by norm_num)
  exact hm.sub (integrable_const _)

theorem mean_excess (hp : p.σ=5) (r : ℝ) :
    E p r id = 25*dens p r/Geo.tail p r-r := by
  have hm : Integrable (fun x => x) p.source :=
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    p.source_moment.1).integrable (by norm_num)
  rw [E,Geo.conditional_formula]
  simp only [id_eq]
  rw [integral_sub hm.integrableOn (integrable_const r),setIntegral_const,smul_eq_mul,Geo.revenue hp]
  change (25*dens p r-Geo.tail p r*r)/Geo.tail p r = _
  rw [sub_div,mul_div_cancel_left₀ _ (Geo.tpos p r).ne']

theorem lower_mean (hp : p.σ=5) (hb : r ≤ b) :
    25*dens p b/Geo.tail p b-b ≤ E p r id := by
  rw [← mean_excess hp]
  exact ordered_average hp hb (monotone_id.monotoneOn _) (mean_source p _) (mean_source p _)

theorem lower_cut (hp : p.σ=5) (hf : ∀ x, 0 ≤ f x) (hc : Measurable f)
    (hm : Measurable T) (ht : ∀ x, Wits.Opt 0.04 f x (T x))
    (hu : Wits.Opt 0.04 f r u) (ha : a ≤ r) :
    E p r (A f T r u) ≤ E p a (A f T r u) :=
  ordered_average hp ha (increasing ht hu)
    (saving_source hf hc hm ht p r u a) (saving_source hf hc hm ht p r u r)

theorem bounds_independent (ha : a ≤ x) (ha' : x ≤ a+w) (hb : b ≤ y) (hb' : y ≤ b+0.025) :
    a+b ≤ x+y ∧ x+y ≤ a+b+(w+0.025) ∧
    (w = 0.1 → x+y ≤ a+b+0.125) ∧ (w = 0.25 → x+y ≤ a+b+0.275) := by
  refine ⟨by linarith,by linarith,?_,?_⟩ <;> intro hw <;> linarith

theorem endpoints (hl : l ≤ 1) (ht : 0 ≤ t) (hV : v ≤ V)
    (hd : D ≤ d) (hm : m ≤ n) (hw : w ≤ x) (ha : a ≤ b) :
    (1-l)*v-x-0.08*t*(d-m)-0.04*t^2-b ≤
      (1-l)*V-w-0.08*t*(D-n)-0.04*t^2-a := by
  have h₁ := mul_le_mul_of_nonneg_left hV (sub_nonneg.mpr hl)
  have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub hd hm) (by positivity : 0 ≤ 0.08*t)
  linarith only [ha,hw,h₁,h₂]

end Wits.Gaussian.V14.Saving
