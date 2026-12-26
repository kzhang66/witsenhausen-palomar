/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp

@[expose] public section

/-! Claim E.18. Calculus of functions that are jointly continuous in a complex
phase and a real parameter and holomorphic in the phase. The class is closed
under the operations in the force formula, including integration over a cell. -/
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
  {V W : Set (ℂ × P)} {f g : ℂ → P → ℂ} {a b : ℝ}

/-- Jointly continuous on V and holomorphic in the first variable. -/
def Holo (V : Set (ℂ × P)) (f : ℂ → P → ℂ) : Prop :=
  ContinuousOn (fun q : ℂ × P => f q.1 q.2) V ∧
    ∀ p, DifferentiableOn ℂ (fun x => f x p) {x | (x,p) ∈ V}

namespace Holo

theorem mono (h : Holo V f) (hs : W ⊆ V) : Holo W f :=
  ⟨h.1.mono hs,fun p => (h.2 p).mono fun _ hx => hs hx⟩

theorem congr (h : Holo V f) (he : ∀ x p, (x,p) ∈ V → g x p = f x p) : Holo V g :=
  ⟨h.1.congr fun q hq => he q.1 q.2 hq,fun p => (h.2 p).congr fun x hx => he x p hx⟩

theorem param {u : P → ℂ} (hu : Continuous u) : Holo V (fun _ p => u p) :=
  ⟨(hu.comp continuous_snd).continuousOn,fun _ => differentiableOn_const _⟩

theorem const (c : ℂ) : Holo V (fun _ _ => c) := param continuous_const

theorem entire {u : ℂ → ℂ} (hu : Differentiable ℂ u) : Holo V (fun x _ => u x) :=
  ⟨(hu.continuous.comp continuous_fst).continuousOn,fun _ => hu.differentiableOn⟩

theorem add (hf : Holo V f) (hg : Holo V g) : Holo V (fun x p => f x p+g x p) :=
  ⟨hf.1.add hg.1,fun p => (hf.2 p).add (hg.2 p)⟩

theorem sub (hf : Holo V f) (hg : Holo V g) : Holo V (fun x p => f x p-g x p) :=
  ⟨hf.1.sub hg.1,fun p => (hf.2 p).sub (hg.2 p)⟩

theorem mul (hf : Holo V f) (hg : Holo V g) : Holo V (fun x p => f x p*g x p) :=
  ⟨hf.1.mul hg.1,fun p => (hf.2 p).mul (hg.2 p)⟩

theorem neg (hf : Holo V f) : Holo V (fun x p => -f x p) :=
  ⟨hf.1.neg,fun p => (hf.2 p).neg⟩

theorem pow (hf : Holo V f) (n : ℕ) : Holo V (fun x p => f x p^n) :=
  ⟨hf.1.pow n,fun p => (hf.2 p).pow n⟩

theorem exp (hf : Holo V f) : Holo V (fun x p => Complex.exp (f x p)) :=
  ⟨hf.1.cexp,fun p => (hf.2 p).cexp⟩

theorem div (hf : Holo V f) (hg : Holo V g) (hn : ∀ x p, (x,p) ∈ V → g x p ≠ 0) :
    Holo V (fun x p => f x p/g x p) :=
  ⟨hf.1.div hg.1 fun q hq => hn q.1 q.2 hq,fun p => (hf.2 p).div (hg.2 p) fun x hx => hn x p hx⟩

theorem sum {ι : Type} {s : Finset ι} {F : ι → ℂ → P → ℂ}
    (h : ∀ i ∈ s, Holo V (F i)) : Holo V (fun x p => ∑ i ∈ s, F i x p) :=
  ⟨continuousOn_finsetSum _ fun i hi => (h i hi).1,
    fun p => DifferentiableOn.fun_sum fun i hi => (h i hi).2 p⟩

/-- Pull back along a continuous change of the parameter. -/
theorem comp (h : Holo V f) {u : Q → P} (hu : Continuous u) :
    Holo {q : ℂ × Q | (q.1,u q.2) ∈ V} (fun x q => f x (u q)) := by
  refine ⟨h.1.comp (continuous_fst.prodMk (hu.comp continuous_snd)).continuousOn
    (fun _ hq => hq),fun q => h.2 (u q)⟩

theorem analytic (h : Holo V f) (p : P) :
    DifferentiableOn ℂ (fun x => f x p) {x | (x,p) ∈ V} := h.2 p

end Holo

theorem slice_open (hV : IsOpen V) (p : P) : IsOpen {x : ℂ | (x,p) ∈ V} :=
  hV.preimage (continuous_id.prodMk continuous_const)

/-- A holomorphic family over a compact interval has a holomorphic integral. -/
theorem holo_integral_at {F : ℂ → ℝ → ℂ} {U : Set ℂ} {x₀ : ℂ} (hU : IsOpen U)
    (hc : ContinuousOn (fun q : ℂ × ℝ => F q.1 q.2) (U ×ˢ uIcc a b))
    (hd : ∀ z ∈ uIcc a b, DifferentiableOn ℂ (fun x => F x z) U) (hx : x₀ ∈ U) :
    DifferentiableAt ℂ (fun x => ∫ z in a..b, F x z) x₀ := by
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp hU x₀ hx
  let δ := ε/4
  have hδ : 0 < δ := by positivity
  have hK : closedBall x₀ (2*δ) ⊆ U := (closedBall_subset_ball (by simp only [δ];linarith)).trans hb
  have hcomp : IsCompact (closedBall x₀ (2*δ) ×ˢ uIcc a b) :=
    (isCompact_closedBall _ _).prod isCompact_uIcc
  obtain ⟨M,hM⟩ := hcomp.exists_bound_of_continuousOn (hc.mono (prod_mono hK subset_rfl))
  have hzc (x) (hx' : x ∈ U) : ContinuousOn (F x) (uIcc a b) :=
    hc.comp (continuousOn_const.prodMk continuousOn_id) fun z hz => ⟨hx',hz⟩
  have hball (x) (hx' : x ∈ ball x₀ δ) : closedBall x δ ⊆ closedBall x₀ (2*δ) :=
    closedBall_subset_closedBall' (by linarith [mem_ball.mp hx'])
  have hbU : ball x₀ δ ⊆ U := fun x hx' =>
    hK (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx'))
  have hder (z) (hz : z ∈ uIcc a b) (x) (hx' : x ∈ ball x₀ δ) :
      HasDerivAt (fun x => F x z) (deriv (fun x => F x z) x) x :=
    ((hd z hz).differentiableAt (hU.mem_nhds (hbU hx'))).hasDerivAt
  have hbd (z) (hz : z ∈ uIcc a b) (x) (hx' : x ∈ ball x₀ δ) :
      ‖deriv (fun x => F x z) x‖ ≤ M/δ := by
    rw [←Complex.cderiv_eq_deriv hU (hd z hz) hδ ((hball x hx').trans hK)]
    refine Complex.norm_cderiv_le hδ fun w hw => ?_
    exact hM (w,z) ⟨hball x hx' (sphere_subset_closedBall hw),hz⟩
  have hm (x) (hx' : x ∈ U) : AEStronglyMeasurable (F x) (volume.restrict (uIoc a b)) :=
    ((hzc x hx').mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hmd : AEStronglyMeasurable (fun z => deriv (fun x => F x z) x₀)
      (volume.restrict (uIoc a b)) := by
    let t : ℕ → ℂ := fun n => ((δ/2/(n+1):ℝ):ℂ)
    have ht0 (n) : t n ≠ 0 := by
      simp only [t]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    have hts (n) : x₀+t n ∈ U := by
      apply hbU
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      exact (div_le_self (by positivity) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])).trans_lt
        (by linarith)
    have hlim : Tendsto t atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall ht0⟩
      have h : Tendsto (fun n : ℕ => δ/2/((n:ℝ)+1)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat (δ/2) |>.comp (tendsto_add_atTop_nat 1) |>.congr
          fun n => by simp
      have h' := (Complex.continuous_ofReal.tendsto 0).comp h
      simpa [t,Function.comp_def] using h'
    have hq (n : ℕ) : AEStronglyMeasurable (fun z => (t n)⁻¹ * (F (x₀+t n) z-F x₀ z))
        (volume.restrict (uIoc a b)) := by
      have h := (hm _ (hts n)).sub (hm _ hx)
      exact h.const_mul ((t n)⁻¹)
    refine aestronglyMeasurable_of_tendsto_ae atTop hq ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun z hz => ?_)
    have h := hasDerivAt_iff_tendsto_slope_zero.mp
      (hder z (uIoc_subset_uIcc hz) x₀ (mem_ball_self hδ))
    exact h.comp hlim

  have h₁ : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (volume.restrict (uIoc a b)) :=
    eventually_of_mem (hU.mem_nhds hx) hm
  have h₂ : IntervalIntegrable (F x₀) volume a b := (hzc x₀ hx).intervalIntegrable
  have h₃ : ∀ᵐ z ∂(volume : Measure ℝ), z ∈ uIoc a b → ∀ x ∈ ball x₀ δ,
      ‖deriv (fun x => F x z) x‖ ≤ (fun _ : ℝ => M/δ) z :=
    ae_of_all _ fun z hz x hx' => hbd z (uIoc_subset_uIcc hz) x hx'
  have h₄ : ∀ᵐ z ∂(volume : Measure ℝ), z ∈ uIoc a b → ∀ x ∈ ball x₀ δ,
      HasDerivAt (fun x => F x z) (deriv (fun x => F x z) x) x :=
    ae_of_all _ fun z hz x hx' => hder z (uIoc_subset_uIcc hz) x hx'
  have h₅ : IntervalIntegrable (fun _ : ℝ => M/δ) volume a b := intervalIntegrable_const
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun x z => deriv (fun x => F x z) x) (Metric.ball_mem_nhds _ hδ) h₁ h₂ hmd h₃ h₅ h₄).2.differentiableAt

theorem Holo.integral [FirstCountableTopology P] (hV : IsOpen V) {F : ℂ → P × ℝ → ℂ}
    (h : Holo {q : ℂ × (P × ℝ) | (q.1,q.2.1) ∈ V} F) (a b : ℝ) :
    Holo V (fun x p => ∫ z in a..b, F x (p,z)) := by
  constructor
  · rw [continuousOn_iff_continuous_restrict]
    have hc : Continuous (Function.uncurry fun (q : V) (z : ℝ) => F q.1.1 (q.1.2,z)) := by
      have := h.1.comp_continuous (f := fun r : V × ℝ => (r.1.1.1,(r.1.1.2,r.2)))
        (by fun_prop) (fun r => r.1.2)
      exact this
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc a b
  intro p x hx
  refine (holo_integral_at (slice_open hV p) ?_ ?_ hx).differentiableWithinAt
  · exact h.1.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
      fun q hq => hq.1
  exact fun z _ => h.2 (p,z)

end Wits.Gaussian.V14.Interpolation.Extension
