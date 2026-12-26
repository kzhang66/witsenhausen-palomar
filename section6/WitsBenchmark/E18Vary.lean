/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP84WideSmooth_T
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

/-! The first variation for the arc and the wide family, in physical coordinates. The sum over interior seams
includes the pinned seam. The derivative of the conditional mean is eliminated
by the two endpoint comparisons in CP83. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Trial.Force
open Central Parameters Reference
set_option maxHeartbeats 18000000
set_option maxRecDepth 56000
set_option Elab.async false
set_option autoImplicit false
variable {m : ℕ}

structure Family (m : ℕ) where
  level : ℝ
  nodes : ℝ → Fin (m+2) → ℝ
  coeff : Fin (m+1) → Polynomial
  arg : ℝ → ℝ
  ends : ∀ t, nodes t 0 = -level ∧ nodes t (Fin.last (m+1)) = level
  node : ∀ j, ContDiff ℝ 1 (fun t => nodes t j)
  value : ∀ i, ContDiff ℝ 1 (fun p : ℝ × ℝ => trial (coeff i) (arg p.1) p.2)

namespace Family
variable (q : Family m) {a : ℝ}

def field (i : Fin (m+1)) (t x : ℝ) := u (q.nodes t) q.coeff (q.arg t) i x
def fit (a : ℝ) := baseFit classical q.level (q.nodes a) q.coeff (q.arg a)
def slope (a : ℝ) := staticSlope classical q.level (q.nodes a) q.coeff (q.arg a)
def jump (a : ℝ) := staticJump classical q.level (q.nodes a) q.coeff (q.arg a)
def speed (a : ℝ) (j : Fin (m+2)) := deriv (fun t => q.nodes t j) a
def ell (i : Fin (m+1)) (a x : ℝ) := deriv (fun t => q.field i t x) a
def localIntegral (a : ℝ) (i : Fin (m+1)) :=
  ∫ x in q.nodes a i.castSucc..q.nodes a i.succ, 2*q.slope a i x*q.ell i a x*dens classical x
def terms (a : ℝ) :=
  (∑ i, q.localIntegral a i) + ∑ j : Fin m, dens classical (q.nodes a j.succ.castSucc) *
    q.speed a j.succ.castSucc * q.jump a j
def integrand (a : ℝ) (i : Fin (m+1)) (t x : ℝ) :=
  row 0.04 (R (q.fit a)) x (q.field i t x) * dens classical x
def frozen (a t : ℝ) :=
  ∑ i : Fin (m+1), ∫ x in q.nodes t i.castSucc..q.nodes t i.succ, q.integrand a i t x
def coordinate (i : Fin (m+1)) (t x : ℝ) :=
  2*(x-q.nodes t i.castSucc)/(q.nodes t i.succ-q.nodes t i.castSucc)-1
def ordered (a : ℝ) := ∀ i : Fin (m+1), 1 < q.nodes a i.succ-q.nodes a i.castSucc

theorem field_smooth (i : Fin (m+1)) (d : ℝ → ℝ)
    (hd : ContDiff ℝ 1 d) (ho : ∀ s, q.ordered (d s)) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => q.field i (d p.1) p.2) := by
  have h₁ : ContDiff ℝ 1 (fun p : ℝ × ℝ => d p.1) := hd.comp contDiff_fst
  have hl := (q.node i.castSucc).comp h₁
  have hr := (q.node i.succ).comp h₁
  have hz : ContDiff ℝ 1 (fun p : ℝ × ℝ => q.coordinate i (d p.1) p.2) :=
    ((contDiff_const.mul (contDiff_snd.sub hl)).div (hr.sub hl)
      (fun p => ne_of_gt (lt_trans zero_lt_one (ho p.1 i)))).sub contDiff_const
  exact (q.value i).comp (h₁.prodMk hz)

theorem field_at (i : Fin (m+1)) (ha : q.ordered a) (x : ℝ) :
    HasDerivAt (fun t => q.field i t x) (q.ell i a x) a := by
  have hl := (q.node i.castSucc).differentiable one_ne_zero a
  have hr := (q.node i.succ).differentiable one_ne_zero a
  have hz : DifferentiableAt ℝ (fun t => q.coordinate i t x) a :=
    ((differentiableAt_const _).mul ((differentiableAt_const _).sub hl)
      |>.div (hr.sub hl) (ne_of_gt (lt_trans zero_lt_one (ha i)))).sub (differentiableAt_const _)
  have hv := (q.value i).differentiable one_ne_zero (a,q.coordinate i a x)
  have h : DifferentiableAt ℝ (fun t => q.field i t x) a :=
    DifferentiableAt.comp (g := fun p : ℝ × ℝ => trial (q.coeff i) (q.arg p.1) p.2)
      (f := fun t => (t,q.coordinate i t x)) a hv (differentiableAt_fun_id.prodMk hz)
  exact h.hasDerivAt

theorem node_at (j : Fin (m+2)) (a : ℝ) :
    HasDerivAt (fun t => q.nodes t j) (q.speed a j) a :=
  ((q.node j).differentiable (by simpa using le_rfl) a).hasDerivAt


theorem smooth_fiber (i : Fin (m+1)) (d : ℝ → ℝ) (hd : ContDiff ℝ 1 d)
    (ho : ∀ s, q.ordered (d s)) (hr : ContDiff ℝ 1 (R (q.fit a))) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => q.integrand a i (d p.1) p.2) := by
  have hf : ContDiff ℝ 1 (dens classical) := by
    rw [show dens classical = fun x => (Real.sqrt (2*Real.pi))⁻¹/5 * Real.exp (-(x^2)/50)
      from funext (dens_eq rfl)]
    simp only [div_eq_mul_inv]
    exact contDiff_const.mul (Real.contDiff_exp.comp
      ((contDiff_id.pow 2).neg.mul contDiff_const))
  have hv := q.field_smooth i d hd ho
  exact ((contDiff_const.mul ((hv.sub contDiff_snd).pow 2)).add (hr.comp hv)).mul
    (hf.comp contDiff_snd)

theorem priced (i : Fin (m+1)) (hc : Continuous (q.fit a)) (x t : ℝ) :
    q.integrand a i t x = V13.Flow.rowPrice 0.04 (q.fit a) x (q.field i t x) * dens classical x := by
  rw [integrand,row,translated _ hc.measurable,V13.Flow.rowPrice]
  simp only [V13.Flow.gauss_eq]

def sides (a : ℝ) (i : Fin (m+1)) :=
  q.speed a i.succ*q.integrand a i a (q.nodes a i.succ) -
    q.speed a i.castSucc*q.integrand a i a (q.nodes a i.castSucc)

theorem seams (hc : Continuous (q.fit a)) :
    ∑ i, q.sides a i = ∑ j : Fin m,
      dens classical (q.nodes a j.succ.castSucc) * q.speed a j.succ.castSucc * q.jump a j := by
  have h₀ : q.speed a 0 = 0 := by
    unfold speed
    rw [show (fun t => q.nodes t 0) = (fun _ => -q.level) from funext (fun t => (q.ends t).1)]
    exact (hasDerivAt_const a _).deriv
  have h₁ : q.speed a (Fin.last (m+1)) = 0 := by
    unfold speed
    rw [show (fun t => q.nodes t (Fin.last (m+1))) = (fun _ => q.level) from funext (fun t => (q.ends t).2)]
    exact (hasDerivAt_const a _).deriv
  unfold sides
  rw [Finset.sum_sub_distrib,Fin.sum_univ_castSucc,
    Fin.sum_univ_succ (fun i : Fin (m+1) => q.speed a i.castSucc *
      q.integrand a i a (q.nodes a i.castSucc)),Fin.succ_last,Fin.castSucc_zero,h₀,h₁,zero_mul,zero_mul,zero_add,add_zero,
      ←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [q.priced _ hc,q.priced _ hc]
  change q.speed a j.succ.castSucc *
      (V13.Flow.rowPrice 0.04 (q.fit a) (q.nodes a j.succ.castSucc)
        (q.field j.castSucc a (q.nodes a j.succ.castSucc)) * dens classical (q.nodes a j.succ.castSucc)) -
    q.speed a j.succ.castSucc *
      (V13.Flow.rowPrice 0.04 (q.fit a) (q.nodes a j.succ.castSucc)
        (q.field j.succ a (q.nodes a j.succ.castSucc)) * dens classical (q.nodes a j.succ.castSucc)) =
      _ * _ * (V13.Flow.rowPrice 0.04 (q.fit a) (q.nodes a j.succ.castSucc)
        (q.field j.castSucc a (q.nodes a j.succ.castSucc)) -
      V13.Flow.rowPrice 0.04 (q.fit a) (q.nodes a j.succ.castSucc)
        (q.field j.succ a (q.nodes a j.succ.castSucc)))
  ring

theorem branch_rate (ha : q.ordered a) (hc : Continuous (q.fit a))
    (hr : ContDiff ℝ 1 (R (q.fit a)))
    (hg : ∀ x v, HasDerivAt (V13.Flow.rowPrice 0.04 (q.fit a) x)
      (2*V13.Flow.rowSlope 0.04 (q.fit a) x v) v)
    {d : ℝ → ℝ} (hd : ContDiff ℝ 1 d) (ho : ∀ s, q.ordered (d s))
    (he : d 0 = a) (hd' : HasDerivAt d 1 0) (i : Fin (m+1)) :
    HasDerivAt (fun t => ∫ x in q.nodes (d t) i.castSucc..q.nodes (d t) i.succ,
      q.integrand a i (d t) x) (q.localIntegral a i + q.sides a i) 0 := by
  let F := fun t x => q.integrand a i (d t) x
  let G := fun t x => fderiv ℝ (Function.uncurry F) (t,x) ((1:ℝ),(0:ℝ))
  have hf : ContDiff ℝ 1 (Function.uncurry F) := q.smooth_fiber i d hd ho hr
  have hdF (t x : ℝ) : HasDerivAt (fun s => F s x) (G t x) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s,x)) (l := Function.uncurry F) t
      ((hf.differentiable (by simpa [Function.comp_def] using le_rfl) (t,x)).hasFDerivAt)
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have hG : Continuous (Function.uncurry G) :=
    (hf.continuous_fderiv (by simpa using le_rfl)).clm_apply continuous_const
  have value (x : ℝ) : G 0 x = 2*q.slope a i x*q.ell i a x*dens classical x := by
    have h := hdF 0 x
    simp only [F,q.priced i hc] at h
    have hw : HasDerivAt (fun t => q.field i (d t) x) (q.ell i a x) 0 := by
      have h' : HasDerivAt (fun t => q.field i t x) (q.ell i a x) (d 0) :=
        by rw [he];exact q.field_at i ha x
      simpa only [Function.comp_def,mul_one] using h'.comp 0 hd'
    have h' := ((hg x _).comp 0 hw).mul_const (dens classical x)
    rw [he] at h'
    exact h.unique h'
  have node_rate (j) : HasDerivAt (fun t => q.nodes (d t) j) (q.speed a j) 0 := by
    have h := (q.node_at j (d 0)).comp 0 hd'
    simpa only [he,mul_one,Function.comp_def] using h
  have hh := Align.PhaseComparison.variable_rate hf.continuous hG hdF
    ((q.node i.castSucc).continuous.comp hd.continuous)
    ((q.node i.succ).continuous.comp hd.continuous) (node_rate i.castSucc) (node_rate i.succ)
  have hv : G 0 = fun x => 2*q.slope a i x*q.ell i a x*dens classical x := funext value
  simp only [hv,F,Function.comp_apply,he,add_sub_assoc] at hh
  exact hh

theorem variation (ho : ∀ᶠ t in 𝓝 a, q.ordered t)
    (hc : Continuous (q.fit a)) (hr : ContDiff ℝ 1 (R (q.fit a)))
    (hg : ∀ x v, HasDerivAt (V13.Flow.rowPrice 0.04 (q.fit a) x)
      (2*V13.Flow.rowSlope 0.04 (q.fit a) x v) v)
    {w : ℝ} (hw : HasDerivAt (q.frozen a) w a) :
    w = q.terms a := by
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp ho
  let d := fun t : ℝ => a + Real.sin (t/(ε/2)) * (ε/2)
  have hd : ContDiff ℝ 1 d := by
    unfold d
    simp only [div_eq_mul_inv]
    exact contDiff_const.add ((Real.contDiff_sin.comp
      (contDiff_id.mul contDiff_const)).mul contDiff_const)
  have he : d 0 = a := by simp [d]
  have hd' : HasDerivAt d 1 0 := by
    convert ((((hasDerivAt_id' (0:ℝ)).div_const (ε/2)).sin).mul_const (ε/2)).const_add a using 1
    simp [hε.ne']
  have hq (t : ℝ) : q.ordered (d t) := by
    apply hb
    change dist (a + Real.sin (t/(ε/2)) * (ε/2)) a < ε
    rw [Real.dist_eq,add_sub_cancel_left,abs_mul,abs_of_pos (by positivity : 0 < ε/2)]
    exact (mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)).trans_lt (by linarith)
  have hh := HasDerivAt.fun_sum (u:=Finset.univ)
    (A:=fun i t => ∫ x in q.nodes (d t) i.castSucc..q.nodes (d t) i.succ,
      q.integrand a i (d t) x)
    (fun i _ => q.branch_rate ho.self_of_nhds hc hr hg hd hq he hd' i)
  rw [Finset.sum_add_distrib,q.seams hc] at hh
  have hh' : HasDerivAt (q.frozen a) w (d 0) := by rw [he]; exact hw
  have eq := (hh'.comp 0 hd').unique hh
  rwa [mul_one] at eq

end Family
end Wits.Gaussian.V14.Outer.Debit.Moving.Trial.Force
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxHeartbeats 18000000
set_option maxRecDepth 56000
set_option Elab.async false
set_option autoImplicit false
variable {θ a : ℝ}

def model : Force.Family 11 where
  level := 44
  nodes := short
  coeff := cells
  arg := argument
  ends := short_ends
  node := short_cont
  value := V_smooth

theorem fit_eq (ha : Allowed a) : model.fit a = receiver a := by
  have h := posterior (by norm_num : (0:ℝ)<44) (valid ha) (blocks a)
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) classical
  rw [initial] at h
  exact h

theorem same_frozen (ha : Allowed a) (ht : Allowed θ) :
    model.frozen a θ = price a θ := by
  have hs := valid_fit ha θ
  have hi : Integrable (fun x => row 0.04 (R (receiver a)) x (U θ x)) (mu classical 44) :=
    (hs.effort.const_mul 0.04).add hs.est.integral_prod_left
  rw [←frozen_cost ha ht,finite_J_row hs]
  have hh := Moving.split (valid ht) (blocks θ) (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    (fun x => row 0.04 (R (receiver a)) x (U θ x))
    (fun i x => row 0.04 (R (receiver a)) x (u (short θ) cells (argument θ) i x)) hi
    (fun _ _ hx => congrArg (row _ _ _) (one_cell (valid ht)
      (blocks θ) (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) hx _))
  rw [hh]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [←(blocks θ).left,←(blocks θ).right]
  simp only [Force.Family.integrand,fit_eq ha]
  rfl

theorem variation_actual (ha : a ∈ insidePhase) :
    HasDerivAt (price12 classical) (model.terms a) a := by
  have hc : Continuous (model.fit a) := by rw [fit_eq ha.1]; exact receiver_cont ha.1
  have hr : ContDiff ℝ 1 (R (model.fit a)) := by rw [fit_eq ha.1]; exact risk_cont ha.1
  have hg (x v : ℝ) : HasDerivAt (V13.Flow.rowPrice 0.04 (model.fit a) x)
      (2*V13.Flow.rowSlope 0.04 (model.fit a) x v) v := by
    rw [fit_eq ha.1]
    exact V13.Flow.row_gradient (continuous_dens rfl) positive (ordered_at ha.1) 0.04 x v
  have ho : ∀ᶠ t in 𝓝 a, Allowed t :=
    Filter.eventually_of_mem (inside_open.mem_nhds ha) fun _ h => h.1
  have hw : HasDerivAt (model.frozen a) (speedPrice a) a :=
    (price_rate ha.1).congr_of_eventuallyEq (ho.mono fun _ ht => same_frozen ha.1 ht)
  rw [←model.variation ho hc hr hg hw]
  exact exact_price_derivative ha

theorem ph6_force_arc (ht : θ ∈ Icc (0:ℝ) (phase+0.070)) :
    HasDerivAt InnerPaper.Near.TrialGrid.arcCost (model.terms θ) θ :=
  variation_actual (arc_interior ht)

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Wide13.Decoder
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxHeartbeats 18000000
set_option maxRecDepth 56000
set_option Elab.async false
set_option autoImplicit false
variable {θ a : ℝ}

def model : Force.Family 12 where
  level := 49.4
  nodes := Trial.wide
  coeff := cells
  arg := argument
  ends := wide_ends
  node := wide_cont
  value := V_smooth

theorem fit_eq (ha : Allowed a) : model.fit a = receiver a := by
  have h := posterior (by norm_num : (0:ℝ)<49.4) (valid ha) (blocks a)
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) classical
  rw [initial] at h
  exact h

theorem same_frozen (ha : Allowed a) (ht : Allowed θ) :
    model.frozen a θ = price a θ := by
  have hs := valid_fit ha θ
  have hi : Integrable (fun x => row 0.04 (R (receiver a)) x (U θ x)) (mu classical 49.4) :=
    (hs.effort.const_mul 0.04).add hs.est.integral_prod_left
  rw [←frozen_cost ha ht,finite_J_row hs]
  have hh := Moving.split (valid ht) (blocks θ) (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    (fun x => row 0.04 (R (receiver a)) x (U θ x))
    (fun i x => row 0.04 (R (receiver a)) x (u (Trial.wide θ) cells (argument θ) i x)) hi
    (fun _ _ hx => congrArg (row _ _ _) (one_cell (valid ht)
      (blocks θ) (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) hx _))
  rw [hh]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [←(blocks θ).left,←(blocks θ).right]
  simp only [Force.Family.integrand,fit_eq ha]
  rfl

theorem variation_actual (ha : a ∈ insidePhase) :
    HasDerivAt InnerPaper.Near.TrialGrid.wideCost (model.terms a) a := by
  have hc : Continuous (model.fit a) := by rw [fit_eq ha.1]; exact receiver_cont ha.1
  have hr : ContDiff ℝ 1 (R (model.fit a)) := by rw [fit_eq ha.1]; exact risk_cont ha.1
  have hg (x v : ℝ) : HasDerivAt (V13.Flow.rowPrice 0.04 (model.fit a) x)
      (2*V13.Flow.rowSlope 0.04 (model.fit a) x v) v := by
    rw [fit_eq ha.1]
    exact V13.Flow.row_gradient (continuous_dens rfl) positive (ordered_at ha.1) 0.04 x v
  have ho : ∀ᶠ t in 𝓝 a, Allowed t :=
    Filter.eventually_of_mem (inside_open.mem_nhds ha) fun _ h => h.1
  have hw : HasDerivAt (model.frozen a) (speedPrice a) a :=
    (price_rate ha.1).congr_of_eventuallyEq (ho.mono fun _ ht => same_frozen ha.1 ht)
  rw [←model.variation ho hc hr hg hw]
  exact exact_price_derivative ha

theorem ph6_force_wide (ht : |θ-phase| ≤ 0.12) :
    HasDerivAt InnerPaper.Near.TrialGrid.wideCost (model.terms θ) θ :=
  variation_actual (wide_interior ht)

end Wits.Gaussian.V14.Outer.Wide13.Decoder
end
