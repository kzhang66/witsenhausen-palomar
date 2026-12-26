/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingKnot
public import WitsBenchmark.V14SavingRatio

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

omit [IsProbabilityMeasure μ] in
theorem split_tail (hf : Integrable f μ) (hab : a ≤ b) :
    (∫ x in Ioi a, f x ∂μ) = (∫ x in Ioc a b, f x ∂μ)+(∫ x in Ioi b, f x ∂μ) := by
  have h : Ioi a = Ioc a b ∪ Ioi b := by
    ext x; simp only [mem_Ioi,mem_union,mem_Ioc]
    constructor
    · exact fun h => (le_or_gt x b).imp_left (fun y => ⟨h,y⟩)
    exact fun h => h.elim (·.1) (fun h' => hab.trans_lt h')
  have hd : Disjoint (Ioc a b) (Ioi b) :=
    disjoint_left.mpr (fun _ h g => not_lt_of_ge h.2 g)
  rw [h,setIntegral_union hd measurableSet_Ioi hf.integrableOn hf.integrableOn]

theorem part_moment (hp : p.σ=5) (hab : a ≤ b) :
    (∫ x in Ioc a b, x ∂p.source) = 25*(dens p a-dens p b) := by
  have hi : Integrable (fun x : ℝ => x) p.source :=
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    p.source_moment.1).integrable (by norm_num)
  have h := split_tail hi hab
  rw [Geo.revenue hp,Geo.revenue hp] at h
  linarith only [h]

def hat (p : Parameters) (r a b u v : ℝ) :=
  let mass := Geo.tail p (r+a)-Geo.tail p (r+b)
  let moment := 25*(dens p (r+a)-dens p (r+b))
  ((r+b)*mass-moment)/(b-a)*u+(moment-(r+a)*mass)/(b-a)*v

theorem hat_integral (hp : p.σ=5) (r u v : ℝ) (hab : a ≤ b) :
    Integrable (fun x => chord a b u v (x-r)) p.source ∧
    (∫ x in Ioc (r+a) (r+b), chord a b u v (x-r) ∂p.source) = hat p r a b u v := by
  have hi : Integrable (fun x : ℝ => x) p.source :=
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    p.source_moment.1).integrable (by norm_num)
  have he (x : ℝ) : chord a b u v (x-r) =
      (r+b-x)/(b-a)*u+(x-(r+a))/(b-a)*v := by unfold chord; ring
  simp_rw [he]
  have h₁ : Integrable (fun x => r+b-x) p.source := (integrable_const _).sub hi
  have h₂ : Integrable (fun x => x-(r+a)) p.source := hi.sub (integrable_const _)
  have h₃ := (h₁.div_const (b-a)).mul_const u
  have h₄ := (h₂.div_const (b-a)).mul_const v
  refine ⟨h₃.add h₄,?_⟩
  have hs : r+a ≤ r+b := by linarith
  rw [integral_add h₃.integrableOn h₄.integrableOn,integral_mul_const,integral_mul_const,
    integral_div,integral_div,integral_sub (integrable_const _) hi.integrableOn,
    integral_sub hi.integrableOn (integrable_const _),part_moment hp hs,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,Geo.span p hs]
  unfold hat
  ring

theorem hat_bound (hp : p.σ=5) (hf : ConvexOn ℝ (Ici 0) f)
    (hi : Integrable (fun x => f (x-r)) p.source)
    (ha : 0 ≤ a) (hab : a < b) (hu : f a ≤ u) (hv : f b ≤ v) :
    (∫ x in Ioc (r+a) (r+b), f (x-r) ∂p.source) ≤ hat p r a b u v := by
  obtain ⟨h₁,h₂⟩ := hat_integral hp r u v hab.le
  rw [←h₂]
  apply setIntegral_mono_on hi.integrableOn h₁.integrableOn measurableSet_Ioc
  exact fun x hx => interpolation hf ha hab
    ⟨by linarith only [hx.1],by linarith only [hx.2]⟩ hu hv

end Wits.Gaussian.V14.Saving
