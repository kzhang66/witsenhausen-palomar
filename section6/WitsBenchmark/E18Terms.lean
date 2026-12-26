/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E18Bridge

@[expose] public section

/-! Claim E.18. The physical first variation equals the translated force of the
coefficient tables, for the arc and for the wide family. -/
open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000
open Bernstein.Tables Outer.Debit.Moving Outer.Debit.Moving.Trial

/-! ### Translation of the observation -/

theorem slope_shift {b b' : ℝ → ℝ} {s : ℝ} (hb : ∀ y, b y = b' (y-s)+s) (K X v : ℝ) :
    V13.Flow.rowSlope K b X v = V13.Flow.rowSlope K b' (X-s) (v-s) := by
  unfold V13.Flow.rowSlope
  rw [←integral_sub_right_eq_self (fun y => (v-s-b' y)*(1+(v-s-b' y)*(y-(v-s))/2)*
    V13.Flow.gauss (y-(v-s))) s]
  congr 1
  · ring
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h₁ : v-b y = v-s-b' (y-s) := by rw [hb]; ring
  have h₂ : y-v = y-s-(v-s) := by ring
  simp only
  rw [h₁,h₂]

theorem price_shift {b b' : ℝ → ℝ} {s : ℝ} (hb : ∀ y, b y = b' (y-s)+s) (K X v : ℝ) :
    V13.Flow.rowPrice K b X v = V13.Flow.rowPrice K b' (X-s) (v-s) := by
  unfold V13.Flow.rowPrice
  rw [←integral_sub_right_eq_self (fun y => (v-s-b' y)^2*V13.Flow.gauss (y-(v-s))) s]
  congr 1
  · ring
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h₁ : v-b y = v-s-b' (y-s) := by rw [hb]; ring
  have h₂ : y-v = y-s-(v-s) := by ring
  simp only
  rw [h₁,h₂]

/-- A physical family which reads the coefficient tables at the phase `X`. -/
structure Match {m : ℕ} (q : Force.Family m) (t : Trial m) (X : ℝ → ℝ) : Prop where
  nodes : ∀ θ j, q.nodes θ j = cutPos (X θ) (t.cuts j)
  coeff : q.coeff = t.cells
  arg : q.arg = X
  rate : ∀ θ, HasDerivAt X t.rate θ

theorem trial_cont (p : Outer.Polynomial) (x : ℝ) : Continuous (Outer.trial p x) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have h := (poly_deriv (hasDerivAt_const (z:ℂ) (x:ℂ)) (hasDerivAt_id' (z:ℂ)) 0
    p).real_of_complex
  refine h.continuousAt.congr (Eventually.of_forall fun t => ?_)
  simp only
  rw [poly_real,Complex.ofReal_re]
  rfl

theorem gauss_cont : Continuous V13.Flow.gauss := by unfold V13.Flow.gauss; fun_prop
theorem density_cont (l r : ℝ) : Continuous (Bernstein.Tables.density l r) := by
  unfold Bernstein.Tables.density Bernstein.Arithmetic.normal blend
  fun_prop

namespace Match
variable {m : ℕ} {q : Force.Family m} {t : Trial m} {X : ℝ → ℝ} {U : Set ℂ} {B θ : ℝ} {I : Set ℝ}

theorem width (hq : Match q t X) (h : t.shape.Good U B) (hx : (X θ:ℂ) ∈ U) (i : Fin (m+1)) :
    q.nodes θ i.castSucc < q.nodes θ i.succ := by
  have h₁ := h.lengthRe i _ hx
  rw [t.length_real,Complex.ofReal_re] at h₁
  rw [hq.nodes,hq.nodes]
  linarith only [h₁]

/-- The physical posterior is the translated posterior of the real family. -/
theorem fit (hq : Match q t X) {h : t.shape.Good U B} (hi : h.Inner I) (hx : X θ ∈ I) (y : ℝ) :
    q.fit θ y = (t.family (X θ)).fit (y-(t.family (X θ)).shift)+(t.family (X θ)).shift := by
  set g := t.family (X θ) with hg
  set s := g.shift with hs
  have hw := hq.width h (hi.mem hx)
  have hr (i : Fin (m+1)) (z : ℝ) : Outer.trial (q.coeff i) (q.arg θ) z = g.r i z+s := by
    rw [hq.coeff,hq.arg,Family.r,sub_add_cancel]
    rfl
  have hj (i : Fin (m+1)) (y z : ℝ) : Bernstein.Tables.density (q.nodes θ i.castSucc) (q.nodes θ i.succ) z*
      V13.Flow.gauss (y-(g.r i z+s)) = g.joint (y-s) i z := by
    rw [hq.nodes,hq.nodes,Family.joint,show y-(g.r i z+s) = y-s-g.r i z by ring]
    rfl
  have hc₀ (i : Fin (m+1)) : Continuous (g.r i) :=
    (trial_cont _ _).fun_sub continuous_const
  have hc (i : Fin (m+1)) : Continuous (g.joint (y-s) i) :=
    (density_cont _ _).fun_mul (gauss_cont.comp (continuous_const.fun_sub (hc₀ i)))
  have hm : V13.FixedPath.mass (mu Reference.classical q.level)
      (basic (q.nodes θ) q.coeff (q.arg θ)) 0 0 y = g.total (y-s) := by
    have h₁ := source_integral (P := q.coeff) (x := q.arg θ) (q.ends θ).1 (q.ends θ).2 hw
      (F := fun v => V13.Flow.gauss (y-v)) (gauss_cont.comp (by fun_prop))
    rw [Family.total]
    refine Eq.trans ?_ (h₁.trans (Finset.sum_congr rfl fun i _ => ?_))
    · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [V13.FixedPath.bell,V13.FixedPath.atTime,V13.FixedPath.position,zero_mul,add_zero]
    refine intervalIntegral.integral_congr fun z _ => ?_
    (ring_nf; field_simp; ring)
    rw [hr,hj]
  have hn : V13.FixedPath.avg (mu Reference.classical q.level)
      (basic (q.nodes θ) q.coeff (q.arg θ)) 0 (V13.FixedPath.factor y 0 0) =
      g.moment (y-s)+s*g.total (y-s) := by
    have h₁ := source_integral (P := q.coeff) (x := q.arg θ) (q.ends θ).1 (q.ends θ).2 hw
      (F := fun v => v*V13.Flow.gauss (y-v)) (continuous_id.fun_mul (gauss_cont.comp (by fun_prop)))
    have h₂ : ∫ u, basic (q.nodes θ) q.coeff (q.arg θ) u*
        V13.Flow.gauss (y-basic (q.nodes θ) q.coeff (q.arg θ) u) ∂mu Reference.classical q.level =
        V13.FixedPath.avg (mu Reference.classical q.level)
          (basic (q.nodes θ) q.coeff (q.arg θ)) 0 (V13.FixedPath.factor y 0 0) := by
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [V13.FixedPath.factor,V13.FixedPath.bell,V13.FixedPath.atTime,
        V13.FixedPath.position,zero_mul,add_zero,sub_zero]
    rw [←h₂,h₁,Family.moment,Family.total,Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold V13.FixedPath.referenceW
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add
      (((hc i).fun_mul (hc₀ i)).intervalIntegrable _ _)
      ((continuous_const.fun_mul (hc i)).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun z _ => ?_
    try simp only
    rw [hr,←hj]
    ring
  have ht : g.total (y-s) ≠ 0 := by
    have h₁ := h.total_ne (hi.real_region hx (y-s))
    rw [t.total_real] at h₁
    exact fun h₂ => h₁ (by rw [←hg,h₂,Complex.ofReal_zero])
  change V13.FixedPath.post _ _ 0 0 y = _
  rw [V13.FixedPath.post,hm,hn,Family.fit,add_div,mul_div_assoc,div_self ht,mul_one]

theorem policy (hq : Match q t X) (h : t.shape.Good U B) (hx : (X θ:ℂ) ∈ U) (i : Fin (m+1))
    (z : ℝ) : u (q.nodes θ) q.coeff (q.arg θ) i
      (blend (q.nodes θ i.castSucc) (q.nodes θ i.succ) z) =
        (t.family (X θ)).r i z+(t.family (X θ)).shift := by
  rw [u,unit_arg (hq.width h hx i),hq.coeff,hq.arg,Family.r,sub_add_cancel]
  rfl

theorem slope (hq : Match q t X) {h : t.shape.Good U B} (hi : h.Inner I) (hx : X θ ∈ I)
    (i : Fin (m+1)) (z : ℝ) :
    q.slope θ i (blend (q.nodes θ i.castSucc) (q.nodes θ i.succ) z) =
      givenRow true (t.family (X θ)).fit (X θ) (t.family (X θ)).shift (t.cuts i.castSucc)
        (t.cuts i.succ) (t.cells i) z := by
  change V13.Flow.rowSlope 0.04 (q.fit θ) _ (u (q.nodes θ) q.coeff (q.arg θ) i _) = _
  rw [slope_shift (hq.fit hi hx),hq.policy h (hi.mem hx),add_sub_cancel_right,hq.nodes,hq.nodes]
  rfl

theorem price (hq : Match q t X) {h : t.shape.Good U B} (hi : h.Inner I) (hx : X θ ∈ I)
    (i : Fin (m+1)) (z : ℝ) :
    V13.Flow.rowPrice 0.04 (q.fit θ) (blend (q.nodes θ i.castSucc) (q.nodes θ i.succ) z)
      (u (q.nodes θ) q.coeff (q.arg θ) i (blend (q.nodes θ i.castSucc) (q.nodes θ i.succ) z)) =
      (t.family (X θ)).cutCost (t.family (X θ)).fit i z := by
  rw [price_shift (hq.fit hi hx),hq.policy h (hi.mem hx),add_sub_cancel_right,hq.nodes,hq.nodes]
  rfl

theorem speed (hq : Match q t X) (j : Fin (m+2)) :
    q.speed θ j = cutVel (X θ) t.rate (t.cuts j) := by
  have h₁ : (fun θ => q.nodes θ j) = fun θ => cutPos (X θ) (t.cuts j) :=
    funext fun θ => hq.nodes θ j
  rw [Force.Family.speed,h₁]
  have h₂ := (cut_deriv (t.cuts j) (X θ)).comp θ (hq.rate θ)
  rw [cut_rate] at h₂
  exact h₂.deriv

/-- The trajectory of the policy at a fixed source point. -/
theorem ell (hq : Match q t X) (h : t.shape.Good U B) (hx : (X θ:ℂ) ∈ U) (i : Fin (m+1)) (z : ℝ) :
    q.ell i θ (blend (q.nodes θ i.castSucc) (q.nodes θ i.succ) z) =
      physicalEll (X θ) t.rate z (t.cuts i.castSucc) (t.cuts i.succ) (t.cells i) := by
  have hw := hq.width h hx i
  set v := blend (q.nodes θ i.castSucc) (q.nodes θ i.succ) z with hv
  let c : ℂ → ℂ := fun w => dotC (fun k => T k w) 0 (t.cuts i.castSucc)
  let e : ℂ → ℂ := fun w => dotC (fun k => T k w) 0 (t.cuts i.succ)
  let c' : ℂ := dotC (fun k => D k (X θ)) 0 (t.cuts i.castSucc)
  let e' : ℂ := dotC (fun k => D k (X θ)) 0 (t.cuts i.succ)
  let Z : ℂ → ℂ := fun w => 2*((v:ℂ)-c w)/(e w-c w)-1
  have hcr (w : ℝ) : c w = (cutPos w (t.cuts i.castSucc):ℂ) := dot_real w 0 _
  have her (w : ℝ) : e w = (cutPos w (t.cuts i.succ):ℂ) := dot_real w 0 _
  have hc : HasDerivAt c c' (X θ) := by
    have h₁ := dot_deriv (hasDerivAt_id' ((X θ:ℝ):ℂ)) 0 (t.cuts i.castSucc)
    rwa [one_mul] at h₁
  have he : HasDerivAt e e' (X θ) := by
    have h₁ := dot_deriv (hasDerivAt_id' ((X θ:ℝ):ℂ)) 0 (t.cuts i.succ)
    rwa [one_mul] at h₁
  have hn : e (X θ)-c (X θ) ≠ 0 := by
    rw [hcr,her,←Complex.ofReal_sub,←hq.nodes θ,←hq.nodes θ]
    exact_mod_cast (sub_pos.mpr hw).ne'
  have hZ₀ : Z (X θ) = z := by
    have h₁ := unit_arg hw z
    simp only [Z]
    rw [hcr,her,←hq.nodes θ,←hq.nodes θ]
    exact_mod_cast h₁
  have hvc : (v:ℂ) = ((1-z)*c (X θ)+(1+z)*e (X θ))/2 := by
    rw [hcr,her,←hq.nodes θ,←hq.nodes θ,hv,blend]
    push_cast
    rfl
  have hZ : HasDerivAt Z (-((1-z)*c'+(1+z)*e')/(e (X θ)-c (X θ))) (X θ) := by
    have h₁ := ((((hasDerivAt_const ((X θ:ℝ):ℂ) (v:ℂ)).sub hc).const_mul 2).div
      (he.sub hc) hn).sub_const 1
    convert h₁ using 1
    try any_goals (funext _; rfl)
    try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
    rw [hvc]
    field_simp
    ring
  have hG := poly_deriv (hasDerivAt_id' ((X θ:ℝ):ℂ)) hZ 0 (t.cells i)
  rw [hZ₀,one_mul] at hG
  have hR := hG.real_of_complex.comp θ (hq.rate θ)
  have hf : (fun θ' => q.field i θ' v) =ᶠ[𝓝 θ] (fun x : ℝ => (polyC (fun k => T k (x:ℂ))
      (fun k => T k (Z x)) 0 (t.cells i)).re) ∘ X := by
    refine Eventually.of_forall fun θ' => ?_
    have h₁ : Z (X θ') = ((2*(v-q.nodes θ' i.castSucc)/(q.nodes θ' i.succ-q.nodes θ' i.castSucc)-1:ℝ):ℂ) := by
      simp only [Z]
      rw [hcr,her,←hq.nodes θ',←hq.nodes θ']
      push_cast
      rfl
    simp only [Function.comp_apply]
    rw [h₁,poly_real,Complex.ofReal_re,Force.Family.field,u,hq.coeff,hq.arg]
    rfl
  rw [Force.Family.ell,(hR.congr_of_eventuallyEq hf).deriv]
  have h₂ : ((physicalEll (X θ) t.rate z (t.cuts i.castSucc) (t.cuts i.succ) (t.cells i):ℝ):ℂ) =
      (polyC (fun k => D k (X θ:ℂ)) (fun k => T k (z:ℂ)) 0 (t.cells i)+
        -((1-z)*c'+(1+z)*e')/(e (X θ)-c (X θ))*
          polyC (fun k => T k (X θ:ℂ)) (fun k => D k (z:ℂ)) 0 (t.cells i))*(t.rate:ℂ) := by
    rw [←t.ell_real i z]
    change (t.rate:ℂ)*polyC (fun k => D k (X θ:ℂ)) (fun k => T k (z:ℂ)) 0 (t.cells i)-
      2*(((1-(z:ℂ))*((t.rate:ℂ)*c')+(1+(z:ℂ))*((t.rate:ℂ)*e'))/2)/(e (X θ)-c (X θ))*
      polyC (fun k => T k (X θ:ℂ)) (fun k => D k (z:ℂ)) 0 (t.cells i) = _
    field_simp
    ring
  have h₃ := congrArg Complex.re h₂
  rw [Complex.ofReal_re,Complex.re_mul_ofReal] at h₃
  exact h₃.symm

/-- The physical first variation is the translated force of the tables. -/
theorem terms (hq : Match q t X) {h : t.shape.Good U B} (hi : h.Inner I) (hx : X θ ∈ I) :
    q.terms θ = (t.family (X θ)).continuousForce := by
  have hU := hi.mem hx
  have hw := hq.width h hU
  rw [Force.Family.terms,Family.continuousForce,Family.exactMaterial,Family.boundary]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Force.Family.localIntegral,cell_integral (hw i)]
    refine intervalIntegral.integral_congr fun z _ => ?_
    beta_reduce
    rw [hq.slope hi hx,hq.ell h hU]
    change _ = Bernstein.Tables.density (cutPos (X θ) (t.cuts i.castSucc)) (cutPos (X θ) (t.cuts i.succ)) z*
      (2*givenRow true (t.family (X θ)).fit (X θ) (t.family (X θ)).shift (t.cuts i.castSucc)
        (t.cuts i.succ) (t.cells i) z*
        physicalEll (X θ) t.rate z (t.cuts i.castSucc) (t.cuts i.succ) (t.cells i))
    rw [density_dens,←hq.nodes θ,←hq.nodes θ]
    ring
  refine Finset.sum_congr rfl fun k _ => ?_
  have h₁ : blend (q.nodes θ k.castSucc.castSucc) (q.nodes θ k.castSucc.succ) 1 =
      q.nodes θ k.succ.castSucc := by
    rw [blend,Fin.succ_castSucc]; ring
  have h₂ : blend (q.nodes θ k.succ.castSucc) (q.nodes θ k.succ.succ) (-1) =
      q.nodes θ k.succ.castSucc := by rw [blend]; ring
  have h₃ := hq.price hi hx k.castSucc 1
  have h₄ := hq.price hi hx k.succ (-1)
  rw [h₁] at h₃
  rw [h₂] at h₄
  have h₅ : q.jump θ k = (t.family (X θ)).jump (t.family (X θ)).fit k := by
    rw [Family.jump,←h₃,←h₄]
    rfl
  rw [h₅,hq.speed,hq.nodes,dens_classical]
  change _ = Bernstein.Arithmetic.normal (cutPos (X θ) (t.cuts k.succ.castSucc)/5)/5*
    (cutVel (X θ) t.rate (t.cuts k.succ.castSucc)*
      (t.family (X θ)).jump (t.family (X θ)).fit k)
  ring

end Match

/-! ### The two families -/

theorem arcX_rate (θ : ℝ) : HasDerivAt arcX (2/pin) θ := by
  have h := (((hasDerivAt_id θ).const_mul 2).div_const pin).sub_const 1
  rw [mul_one] at h
  exact h
theorem wideX_rate (θ : ℝ) : HasDerivAt wideX 6.25 θ := by
  have h := ((hasDerivAt_id θ).sub_const pin).div_const 0.16
  refine HasDerivAt.congr_deriv (h) (Eq.symm ?_)
  norm_num

/-- `model.terms = continuousForce` for the arc: use with `Arc.Endpoint.Right.model`. -/
theorem arc_terms {q : Force.Family 11} (h₁ : q.nodes = short) (h₂ : q.coeff = Outer.Arc.cells)
    (h₃ : q.arg = Outer.Arc.argument) {θ : ℝ} (hθ : |arcX θ| < 1.05) :
    q.terms θ = (arcFamily (arcX θ)).continuousForce := by
  have hq : Match q arcTrial arcX := by
    refine ⟨fun θ j => ?_,h₂,h₃,arcX_rate⟩
    rw [h₁]
    rfl
  rw [←arc_family]
  exact hq.terms arc_inner hθ

/-- The same for the wide family. -/
theorem wide_terms {q : Force.Family 12} (h₁ : q.nodes = Outer.Debit.Moving.Trial.wide) (h₂ : q.coeff = Outer.Wide13.cells)
    (h₃ : q.arg = Outer.Wide13.argument) {θ : ℝ} (hθ : |wideX θ| < 1.13) :
    q.terms θ = (wideFamily (wideX θ)).continuousForce := by
  have hq : Match q wideTrial wideX := by
    refine ⟨fun θ j => ?_,h₂,h₃,wideX_rate⟩
    rw [h₁]
    rfl
  rw [←wide_family]
  exact hq.terms wide_inner hθ

end Wits.Gaussian.V14.Interpolation.Extension
