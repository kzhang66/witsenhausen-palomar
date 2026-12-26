/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCoreLocation
public import WitsBenchmark.V14BridgeCoreCentral

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference V13.FixedPath ClassicalBounds
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {θ x w a b : ℝ} {v : Fin 14 → ℝ} {j : Fin 13} {T S : ℝ → ℝ}

/-- Only the true rows retained up to the second cutoff enter the norm. -/
def kept := Icc (-48.5:ℝ) 48.5
def err (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) :=
  Arc.residualD T θ v (Arc.label θ v)
def trimmed (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) :=
  Real.sqrt (∫ x in kept, err T θ v x ^ 2 ∂classical.source)
def Slopes (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) :=
  ∀ i, Inner i → slope T (lo θ v i) (hi θ v i)

/-- This implication allows either constant continuation in the paper
    or any other integrable continuation satisfying the same estimate. -/
theorem keep_budget (he : ∀ᵐ x ∂classical.source, x ∈ kept → T x = S x)
    (hi : Integrable (fun x => err S θ v x ^ 2) classical.source)
    (hb : budget θ v (Arc.Wcost S θ v (Arc.label θ v))) :
    budget θ v (trimmed T θ v) := by
  have hf : (∫ x in kept, err T θ v x ^ 2 ∂classical.source) =
      ∫ x in kept, err S θ v x ^ 2 ∂classical.source := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet kept from measurableSet_Icc),
      ae_restrict_of_ae he] with x hx he'
    by_cases hy : x ∈ mid
    · simp only [err,Arc.residualD,indicator_of_mem hy,he' hx]
    · simp only [err,Arc.residualD,indicator_of_notMem hy]
  have hm : trimmed T θ v ≤ Arc.Wcost S θ v (Arc.label θ v) := by
    rw [trimmed,hf]
    exact Real.sqrt_le_sqrt (setIntegral_le_integral hi (.of_forall fun _ => sq_nonneg _))
  apply le_trans _ hb
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hm 2) (by norm_num))

theorem kept_probe (ht : T ∈ classical.canonical)
    (h : trimmed T θ v ≤ 1.30e-10) (hc : |(a+b)/2| ≤ 36.9) :
    ∃ x ∈ middle a b, |err T θ v x| < 0.003 := by
  have hs : middle a b ⊆ kept := by
    have ha := abs_le.mp hc
    intro x hx
    constructor <;> linarith only [ha.1,ha.2,hx.1,hx.2]
  have hi : Integrable (fun x => err T θ v x ^ 2) classical.source :=
    (Arc.residual_regular ht θ v (Arc.index_meas _ _ _)).2
  by_contra! hn
  have h₀ : IntegrableOn (fun _ => (0.003:ℝ)^2) (middle a b) classical.source :=
    (integrable_const _).integrableOn
  have h₁ := setIntegral_mono_on h₀ hi.integrableOn (show MeasurableSet (middle a b) from measurableSet_Icc)
    (fun y hy => by simpa only [sq_abs] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.003) (hn y hy) 2)
  have h₂ := integral_mono_measure (Measure.restrict_mono hs (le_refl classical.source))
    (Eventually.of_forall fun y => sq_nonneg _) hi.integrableOn
  rw [setIntegral_const,smul_eq_mul] at h₁
  unfold trimmed at h
  linarith only [h₁,h₂,(Real.sqrt_le_iff.mp h).2,mass_middle hc]

theorem on_kept (ht : T ∈ classical.canonical) (g : Box θ v)
    (he : trimmed T θ v ≤ 1.30e-10) (hs : Slopes T θ v) (hj : Inner j)
    (hx : x ∈ Ioo (lo θ v j) (hi θ v j)) :
    |T x-T (midpoint θ v j)| ≤ 0.179 ∧ |T x-phaseCenter θ j| < 0.356 := by
  obtain ⟨hw,hb,hc⟩ := g.spacing hj
  obtain ⟨y,hy,he'⟩ := kept_probe ht he hc
  have hmid : midpoint θ v j ∈ Ioo (lo θ v j) (hi θ v j) := by
    unfold midpoint;constructor <;> linarith only [hw]
  have hy' : y ∈ Ioo (lo θ v j) (hi θ v j) := by
    constructor <;> linarith only [hw,hy.1,hy.2]
  have hm : |x-midpoint θ v j| ≤ 4.25 := by
    unfold midpoint;rw [abs_le];constructor <;> linarith only [hb,hx.1,hx.2]
  have hu : |x-y| ≤ 4.35 := by
    rw [abs_le];constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hb]
  refine ⟨((hs j hj).diff hx hmid).trans (by linarith only [hm]),?_⟩
  obtain ⟨hym,hyj⟩ := g.on_cell hy'
  rw [err,Arc.residualD,indicator_of_mem hym,hyj,same_profile] at he'
  have hp := profile_deviation g.small ((extension_size g.small g.smallV
    (i:=j) (x:=y) ⟨hy'.1.le,hy'.2.le⟩).trans (by norm_num)) j
  have hd := lift_size g.smallV j
  rw [raised,realSignal] at he'
  rw [abs_lt] at he' ⊢
  obtain ⟨ha,ha'⟩ := abs_le.mp ((hs j hj).diff hx hy')
  obtain ⟨hk,hk'⟩ := abs_le.mp hp
  obtain ⟨hl,hl'⟩ := abs_le.mp hd
  constructor <;> linarith only [ha,ha',hk,hk',hl,hl',he'.1,he'.2,hu]

theorem in_cells (ht : T ∈ classical.canonical) (g : Box θ v)
    (he : trimmed T θ v ≤ 1.30e-10) (hs : Slopes T θ v) : InCells T θ v := by
  intro i hi' y hy
  obtain ⟨h,k⟩ := on_kept ht g he hs hi' hy
  exact ⟨h,k.trans (by norm_num)⟩

end Wits.Gaussian.V14.Inward.Reach
