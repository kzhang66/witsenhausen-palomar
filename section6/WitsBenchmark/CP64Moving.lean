/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP64Fixed
public import WitsBenchmark.V13EndFlowBilinear
public import WitsBenchmark.V13EndFlowTerminal
public import WitsBenchmark.V14OuterArcRates
public import WitsBenchmark.V14OuterWide13Rates
public import WitsBenchmark.V14OuterLift12
public import WitsBenchmark.V13EndPathSquare_M

@[expose] public section

-- V14NewGramAbstractCut
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving
open Central Parameters V13.FixedPath
set_option maxHeartbeats 12500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {n : ℕ} {s : Bool} {c v : Fin n → ℝ}
    {η ζ β V t L : ℝ}

/-- The Boolean selects the twelve-cell family. -/
def rate (s : Bool) : ℝ := if s then 0.548 else 0.738
def dc (s : Bool) : ℝ := if s then 1.35 else 1.50

structure Box (s : Bool) (c v : Fin n → ℝ) : Prop where
  count : n ≤ 11
  radius : ∀ i, |c i| ≤ if s then 33 else 41
  speed : ∀ i, |v i| ≤ if s then 0.415 else 0.45

theorem rate_pos (s : Bool) : 0 < rate s := by cases s <;> norm_num [rate]

theorem rate_end (s : Bool) : Real.exp (rate s) < 1+rate s*dc s := by
  cases s
  · change Real.exp 0.738 < 1+(0.738:ℝ)*1.50
    linarith only [Common.exp_endpoint]
  change Real.exp 0.548 < 1+(0.548:ℝ)*1.35
  have h := Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.226)
  have hh : 1.2515 ≤ Real.exp 0.226 := by linarith only [h]
  have h2 := mul_self_le_mul_self (by norm_num) hh
  rw [show (0.548:ℝ) = 1-(0.226+0.226) by norm_num,Real.exp_sub,
    div_lt_iff₀ (Real.exp_pos _),Real.exp_add]
  linarith only [Real.exp_one_lt_d9,h2]

theorem drift_bound (b : Box s c v) (i : Fin n) :
    |c i| *|v i| ≤ 25 * rate s := by
  have h := mul_le_mul (b.radius i) (b.speed i) (abs_nonneg _)
    (show (0:ℝ) ≤ if s then 33 else 41 by split <;> norm_num)
  refine h.trans ?_
  cases s <;> norm_num [rate]

theorem growth (hp : p.σ = 5) (b : Box s c v) (ht : 0 ≤ t) (i : Fin n) :
    dens p (c i+t*v i) ≤ Real.exp (rate s*t)*dens p (c i) := by
  have h := drift_bound b i
  rw [←abs_mul] at h
  have hx := mul_le_mul_of_nonneg_right (abs_le.mp h).1 ht
  rw [dens_change hp]
  apply mul_le_mul_of_nonneg_right _ (gaussianPDFReal_nonneg ..)
  apply Real.exp_le_exp.mpr
  linarith only [hx,sq_nonneg (t*v i)]

def edge (p : Parameters) (c v : Fin n → ℝ) (t : ℝ) (Δ : Fin n → ℝ) :=
  ∑ i, dens p (c i+t*v i)*v i*Δ i

theorem weighted (p : Parameters) (c v : Fin n → ℝ) (hV : 0 ≤ V)
    (hv : (∑ i, dens p (c i)*(v i)^2) = V^2) {Δ : Fin n → ℝ}
    (hz : 0 ≤ ζ) (hΔ : (∑ i, dens p (c i)*(Δ i)^2) ≤ ζ^2) :
    (∑ i, dens p (c i)*|v i| *|Δ i|) ≤ V*ζ := by
  let a := fun i => Real.sqrt (dens p (c i))
  have ha (i) : a i^2 = dens p (c i) := Real.sq_sqrt (gaussianPDFReal_nonneg ..)
  have he (i) : dens p (c i)*|v i| *|Δ i| = a i*|v i| *(a i*|Δ i|) := by rw [←ha];ring
  simp only [he]
  apply le_of_sq_le_sq _ (by positivity)
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => a i*|v i|) (fun i => a i*|Δ i|)).trans ?_
  simp only [mul_pow,ha,sq_abs,hv]
  exact mul_le_mul_of_nonneg_left hΔ (sq_nonneg _)

theorem edge_bound (hp : p.σ = 5) (b : Box s c v) (ht : 0 ≤ t) (hV : 0 ≤ V)
    (hv : (∑ i, dens p (c i)*(v i)^2) = V^2) {Δ : Fin n → ℝ}
    (hz : 0 ≤ ζ) (hΔ : (∑ i, dens p (c i)*(Δ i)^2) ≤ ζ^2) :
    |edge p c v t Δ| ≤ Real.exp (rate s*t)*(V*ζ) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weighted p c v hV hv hz hΔ) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ dens p (c i+t*v i) from gaussianPDFReal_nonneg ..),
    ←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (growth hp b ht i) (abs_nonneg _)) (abs_nonneg _)

theorem free_mass (hp : p.σ = 5) (b : Box s c v) (hV : 0 ≤ V)
    (hv : (∑ i, dens p (c i)*(v i)^2) = V^2) :
    (∑ i, dens p (c i)*|v i|) ≤ V := by
  have h (i : Fin n) : dens p (c i) ≤ 0.08 := by
    rw [dens_eq hp]
    refine (mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (show -(c i^2)/50 ≤ 0 by nlinarith)) (by positivity)).trans ?_
    linarith only [Gap.Lift.normal_high]
  have hm : (∑ i, dens p (c i)) ≤ 1 := by
    refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i).trans ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hh : (n : ℝ) ≤ 11 := by exact_mod_cast b.count
    linarith only [hh]
  simpa only [abs_one,mul_one] using weighted p c v hV hv (Δ:=fun _ => 1)
    (show (0:ℝ) ≤ 1 by norm_num) (by simpa using hm)

def mu (p : Parameters) (L : ℝ) := p.source.restrict (Icc (-L) L)
instance finite (p : Parameters) (L : ℝ) : IsFiniteMeasure (mu p L) := by
  unfold mu
  infer_instance

def strip (c v : Fin n → ℝ) (t : ℝ) (i : Fin n) :=
  Ioc (min (c i) (c i+t*v i)) (max (c i) (c i+t*v i))
def swept (c v : Fin n → ℝ) (t : ℝ) := ⋃ i, strip c v t i
def error (η β V : ℝ) := Real.sqrt (η^2+2.3*β^2*V)

theorem strip_mass (hp : p.σ = 5) (b : Box s c v) (ht : t ∈ Icc (0:ℝ) 1)
    (L : ℝ) (i : Fin n) :
    (mu p L).real (strip c v t i) ≤ 2.1*dens p (c i)*|v i| := by
  let a := c i
  let e := a + t*v i
  have ha : |a| ≤ 41 := (b.radius i).trans (by split <;> norm_num)
  have hv : |v i| ≤ 0.45 := (b.speed i).trans (by split <;> norm_num)
  have hs : |e-a| ≤ |v i| := by
    change |a+t*v i-a| ≤ |v i|
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  have hd : 0 ≤ dens p a := gaussianPDFReal_nonneg ..
  have hlen : max a e-min a e ≤ |v i| := by
    rcases le_total a e with h|h
    · rw [max_eq_right h,min_eq_left h]
      exact (le_abs_self _).trans hs
    rw [max_eq_left h,min_eq_right h,←neg_sub]
    exact (neg_le_abs _).trans hs
  have hcap (x : ℝ) (hx : x ∈ Icc (min a e) (max a e)) : dens p x ≤ 2.1*dens p a := by
    have hh : |x-a| ≤ 0.45 := by
      have h1 := abs_le.mp (hs.trans hv)
      rcases le_total a e with h|h
      · rw [min_eq_left h,max_eq_right h] at hx
        exact abs_le.mpr ⟨by linarith only [hx.1],(sub_le_sub_right hx.2 a).trans h1.2⟩
      rw [min_eq_right h,max_eq_left h] at hx
      exact abs_le.mpr ⟨h1.1.trans (sub_le_sub_right hx.1 a),by linarith only [hx.2]⟩
    have h := mul_le_mul ha hh (abs_nonneg _) (by norm_num)
    rw [←abs_mul] at h
    rw [show x=a+(x-a) by ring,dens_change hp]
    refine mul_le_mul_of_nonneg_right (le_trans (Real.exp_le_exp.mpr ?_) Common.exp_endpoint) hd
    linarith only [(abs_le.mp h).1,sq_nonneg (x-a)]
  have hh : min a e ≤ max a e := min_le_max
  change (p.source.restrict _).real (Ioc (min a e) (max a e)) ≤ 2.1*dens p a*|v i|
  rw [measureReal_restrict_apply measurableSet_Ioc]
  refine (measureReal_mono inter_subset_left).trans ?_
  have hvol := integrate_density p (fun _ => (1:ℝ)) hh
  simp only [setIntegral_const,smul_eq_mul,mul_one,one_mul] at hvol
  rw [hvol]
  refine le_trans (b:=∫ _ in min a e..max a e, 2.1*dens p a)
    (intervalIntegral.integral_mono_on hh ((continuous_dens hp).intervalIntegrable _ _)
      intervalIntegrable_const hcap) ?_
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left hlen (by positivity)

theorem swept_mass (hp : p.σ = 5) (b : Box s c v) (ht : t ∈ Icc (0:ℝ) 1)
    (hV : 0 ≤ V) (hv : (∑ i, dens p (c i)*(v i)^2) = V^2) (L : ℝ) :
    (mu p L).real (swept c v t) ≤ 2.1*V := by
  let μ := mu p L
  have h := measure_iUnion_le (μ:=μ) (strip c v t)
  rw [tsum_fintype] at h
  have h' := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top μ _) h
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _)] at h'
  refine h'.trans ((Finset.sum_le_sum fun i _ => strip_mass hp b ht L i).trans ?_)
  simp only [mul_assoc,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (free_mass hp b hV hv) (by norm_num)

theorem extended (hp : p.σ = 5) (b : Box s c v) (ht : t ∈ Icc (0:ℝ) 1)
    (hV : 0 ≤ V) (hv : (∑ i, dens p (c i)*(v i)^2) = V^2)
    {q G : ℝ → ℝ} (hq : Integrable (fun x => q x ^ 2) (mu p L))
    (hG : Integrable (fun x => G x ^ 2) (mu p L))
    (hs : (∫ x, q x ^ 2 ∂mu p L) ≤ η^2)
    (h : ∀ᵐ x ∂mu p L, (x ∉ swept c v t → G x = q x) ∧
      (x ∈ swept c v t → |G x| ≤ β)) :
    (∫ x, G x ^ 2 ∂mu p L) ≤ error η β V ^ 2 := by
  let S := swept c v t
  have hm : MeasurableSet S := MeasurableSet.iUnion fun _ => measurableSet_Ioc
  have hi := (integrable_const (μ:=mu p L) (β^2)).indicator hm
  have hh : (∫ x, G x ^ 2 ∂mu p L) ≤
      ∫ x, q x ^ 2 + S.indicator (fun _ => β^2) x ∂mu p L := by
    apply integral_mono_ae hG (hq.add hi)
    filter_upwards [h] with x hx
    change G x ^ 2 ≤ q x ^ 2 + S.indicator (fun _ => β^2) x
    by_cases hu : x ∈ S
    · rw [indicator_of_mem hu]
      exact le_add_of_nonneg_of_le (sq_nonneg _) (by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hx.2 hu) 2)
    rw [indicator_of_notMem hu,hx.1 hu,add_zero]
  rw [integral_add hq hi,integral_indicator hm,setIntegral_const,smul_eq_mul] at hh
  rw [error,Real.sq_sqrt (by positivity)]
  have hm' := mul_le_mul_of_nonneg_right (swept_mass hp b ht hV hv L) (sq_nonneg β)
  unfold S at hh
  linarith only [hh,hs,hm',mul_nonneg (sq_nonneg β) hV]


end Wits.Gaussian.V14.Outer.Debit.Moving

end
end

-- V14NewGramAbstractMix
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving
open Central Parameters V13.FixedPath
set_option maxHeartbeats 12500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {n : ℕ} {s : Bool} {c v : Fin n → ℝ}
    {η ζ β V t L : ℝ}


variable {B M A : ℝ}

private theorem increase {f g : ℝ → ℝ} (ht : t ∈ Ioc (0:ℝ) 1)
    (hf : ∀ a ∈ Icc (0:ℝ) 1, HasDerivAt f (g a) a)
    (hg : ∀ a ∈ Ioo (0:ℝ) t, B ≤ g a) :
    f 0+B*t ≤ f t := by
  have h : Icc 0 t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl ht.2
  obtain ⟨a,ha,he⟩ := exists_hasDerivAt_eq_slope f g ht.1
    (fun x hx => (hf x (h hx)).continuousAt.continuousWithinAt)
    (fun x hx => hf x (h (Ioo_subset_Icc_self hx)))
  have hs := hg a ha
  rw [he,sub_zero,le_div_iff₀ ht.1] at hs
  linarith only [hs]

theorem price {J : ℝ → ℝ} {Z K : ℝ → ℝ → ℝ}
    (s : Bool) (hV : 0 ≤ V) (hz : 0 ≤ ζ)
    (hZ : ∀ t ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) 1, HasDerivAt (Z t) (K t a) a)
    (hK : ∀ t ∈ Ioo (0:ℝ) 1, ∀ a ∈ Ioo (0:ℝ) t, B ≤ K t a)
    (hi : ∀ t ∈ Ioo (0:ℝ) 1, -2.8*A*V - Real.exp (rate s*t)*(V*ζ)/2 ≤ Z t 0)
    (hJ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt J (2*Z t t) t) :
    J 0+B-5.6*A*V-dc s*ζ*V ≤ J 1 := by
  let d := V*ζ / rate s
  have hd : 0 ≤ d := div_nonneg (mul_nonneg hV hz) (rate_pos s).le
  have he : Real.exp (rate s)*d ≤ (1+rate s*dc s)*d :=
    mul_le_mul_of_nonneg_right (rate_end s).le hd
  have hc : rate s * d = V*ζ := mul_div_cancel₀ _ (rate_pos s).ne'
  let F := fun t => J t - B*t^2 + 5.6*A*V*t + Real.exp (rate s*t)*d
  let g := fun t => 2*Z t t-B*(2*t)+5.6*A*V+Real.exp (rate s*t)*rate s*d
  have hF (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F (g t) t := by
    have h := hasDerivAt_id' t
    convert (((hJ t ht).sub ((h.pow 2).const_mul B)).add (h.const_mul (5.6*A*V))).add
      (((h.const_mul (rate s)).exp).mul_const d) using 1
    unfold g
    ring
  have h0 : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ g t := by
    intro t ht
    have h := increase ⟨ht.1,ht.2.le⟩ (hZ t (Ioo_subset_Icc_self ht)) (hK t ht)
    unfold g
    rw [mul_assoc (Real.exp _) (rate s),hc]
    linarith only [h,hi t ht]
  have hf := increase (show (1:ℝ) ∈ Ioc (0:ℝ) 1 by norm_num) hF h0
  simp only [F,mul_zero,mul_one,zero_pow (by decide : 2 ≠ 0),one_pow,
    Real.exp_zero,one_mul] at hf
  linarith only [he,hf,congrArg (fun r => dc s * r) hc]


/-- The final payment is the real fitted cost with the original Gaussian
    source restricted to [-L,L]. Only local boundedness is used. -/
theorem fixed {U T : ℝ → ℝ} (hL : 0 < L)
    (hU : Measurable U) (hT : Measurable T)
    (hu : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc (-L) L, |U x| ≤ K)
    (ht : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc (-L) L, |T x| ≤ K)
    (p : Parameters) :
    -2*norm p L U T*Real.sqrt (∫ x, gradient (mu p L) id U 0 0.04 x ^ 2 ∂mu p L) ≤
      deriv (path p L U T) 0 := by
  obtain ⟨C,hC,hU'⟩ := hu
  obtain ⟨D,hD,hT'⟩ := ht
  have hx : ∀ᵐ x ∂mu p L, x ∈ Icc (-L) L := ae_restrict_mem measurableSet_Icc
  have hn : mu p L ≠ 0 := by
    have h := Outer.interval_mass_pos p (show -L < L by linarith)
    have hh := h.trans_le (measureReal_mono (Ioc_subset_Icc_self))
    intro he
    have := congrArg (fun μ : Measure ℝ => μ.real univ) he
    simp [mu,Measure.real] at this
    unfold Measure.real at hh
    exact hh.ne' this
  have h : Data (mu p L) U (T-U) (1+C+D) := by
    refine ⟨hn,by linarith only [hC,hD],hU,hT.sub hU,?_⟩
    filter_upwards [hx] with x h
    refine ⟨by linarith only [hU' _ h,hD],?_⟩
    rw [Pi.sub_apply]
    exact (abs_sub _ _).trans ((add_le_add (hT' x h) (hU' x h)).trans (by linarith))
  have hg : gradient (mu p L) id U (T-U) 0.04 = gradient (mu p L) id U 0 0.04 := by
    funext x
    have he : V13.FixedPath.post (mu p L) U (T-U) 0 = V13.FixedPath.post (mu p L) U 0 0 := by
      funext y
      simp only [V13.FixedPath.post,V13.FixedPath.mass,avg,V13.FixedPath.position,V13.FixedPath.factor,
        V13.FixedPath.bell,atTime,zero_mul,add_zero]
    rw [gradient,gradient,he]
  have hd := directional_bound h (effort_data h hL.le (hx.mono fun _ h => abs_le.mpr h))
    0.04 (show 0 ≤ norm p L U T from Real.sqrt_nonneg _) (norm_sq p L U T)
  rw [hg,←along_cost h] at hd
  exact hd


variable {m : ℕ} {C : Fin (m+1) → V13.Flow.Cell} {sel : Fin n → Fin m}

def contrast (p : Parameters) (C : Fin (m+1) → V13.Flow.Cell)
    (sel : Fin n → Fin m) (i : Fin n) := V13.Flow.jump C (dens p) 0.04 0 (sel i)

theorem free_edges (r : Grid C sel c v) (p : Parameters) (t : ℝ) :
    (∑ k, V13.Flow.atCut C (dens p) t k * V13.Flow.jump C (dens p) 0.04 0 k) =
      edge p c v t (contrast p C sel) := by
  let w := fun k => V13.Flow.atCut C (dens p) t k * V13.Flow.jump C (dens p) 0.04 0 k
  have h : (∑ k, w k) = ∑ i, w (sel i) := by
    have hj : Set.InjOn sel (↑(Finset.univ : Finset (Fin n))) := fun _ _ _ _ h => r.injective h
    rw [← Finset.sum_image hj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hn => ?_
    have hz : (C k.succ).vl = 0 :=
      r.pin k (fun i h => hn (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩))
    simp only [w,V13.Flow.atCut,hz,mul_zero,zero_mul]
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  simp only [w,V13.Flow.atCut,V13.Flow.left,V13.Flow.cut,r.base i,r.dir i,contrast]

theorem integrated (hp : p.σ = 5) (r : Grid C sel c v) (b : Box s c v)
    (hV : 0 ≤ V) (hv : (∑ i, dens p (c i)*(v i)^2) = V^2)
    (hz : 0 ≤ ζ)
    (hd : (∑ i, dens p (c i)*(contrast p C sel i)^2) ≤ ζ^2)
    (hq : ∀ t ∈ Icc (0:ℝ) 1, V13.Flow.fieldNorm C (dens p) t (V13.Flow.fieldQ C) ≤ 2.8*V)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, V13.Flow.fieldNorm C (dens p) t (V13.Flow.Gfield C (dens p) 0.04 0) ≤ A)
    (hK : ∀ t ∈ Ioo (0:ℝ) 1, ∀ a ∈ Ioo (0:ℝ) t, B ≤ V13.Flow.gram C (dens p) 0.04 t a)
    (hM : ∀ a ∈ Icc (0:ℝ) 1,
      V13.Flow.fieldNorm C (dens p) 1 (V13.Flow.gfield C (dens p) 0.04 a) ^ 2 ≤ M) :
    V13.Flow.fitted C (dens p) 0.04 0+B-5.6*A*V-dc s*ζ*V ≤ V13.Flow.fitted C (dens p) 0.04 1 ∧
    0 ≤ M ∧ V13.Flow.fieldNorm C (dens p) 1 (V13.Flow.Gfield C (dens p) 0.04 1) ≤ A+Real.sqrt M := by
  have hf := continuous_dens hp
  have hpos (x : ℝ) : 0 < dens p x := gaussianPDFReal_pos _ _ _ p.Vpos
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  let Z := fun t a => V13.Flow.trial C (dens p) 0.04 t a / 2
  have hx (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      -2.8*A*V-Real.exp (rate s*t)*(V*ζ)/2 ≤ Z t 0 := by
    have ht' := Ioo_subset_Icc_self ht
    have he := (abs_le.mp (edge_bound hp b ht.1.le hV hv hz hd)).1
    rw [←free_edges r] at he
    have hh := V13.Flow.initial_bound hf hpos (r.ordered t ht') (r.ordered 0 h0)
      0.04 (hi t ht') (hq t ht') he
    unfold Z
    linarith only [hh]
  have hdZ (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
      HasDerivAt (Z t) (V13.Flow.gram C (dens p) 0.04 t a) a := by
    convert (V13.Flow.derivative_trial r.join hf hpos (r.ordered a ha) r.smooth 0.04 t).div_const 2 using 1
    ring
  have hdJ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (V13.Flow.fitted C (dens p) 0.04) (2*Z t t) t := by
    rw [show 2*Z t t = V13.Flow.trial C (dens p) 0.04 t t by unfold Z; ring]
    exact V13.Flow.diagonal r.join hf hpos (r.ordered t ht) 0.04
  exact ⟨price s hV hz hdZ hK hx hdJ, (sq_nonneg _).trans (hM 0 h0),
    V13.Flow.terminal_norm r.join hf hpos r.ordered r.smooth 0.04
      (hi 1 (by norm_num)) (fun a ha => Real.le_sqrt_of_sq_le (hM a ha))⟩
end Wits.Gaussian.V14.Outer.Debit.Moving

end
end

-- V14NewGramAbstractLaw
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving
open Central Parameters V13.FixedPath
set_option maxHeartbeats 12500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {n : ℕ} {s : Bool} {c v : Fin n → ℝ}
    {η ζ β V t L : ℝ}

open MovingPanels
variable {P : Panel} {ρ di dout dw : ℝ} {l : Fin n → ℝ}

def contribution (p : Parameters) (c v : Fin n → ℝ) (outer : Bool) :=
  Real.sqrt (∑ i : Fin n, if decide (i.val = 0 ∨ i.val+1 = n) = outer then
    dens p (c i)*(v i)^2 else 0)

theorem parts (p : Parameters) (c v : Fin n → ℝ) (di dout : ℝ) :
    debit di dout (fun i => dens p (c i)) v =
      di*contribution p c v false ^ 2 + dout*contribution p c v true ^ 2 := by
  have h (u : Bool) : 0 ≤ ∑ i : Fin n, if decide (i.val = 0 ∨ i.val+1 = n) = u then
      dens p (c i)*(v i)^2 else 0 := by
    refine Finset.sum_nonneg fun i _ => ?_
    split
    · exact mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)
    exact le_rfl
  rw [contribution,contribution,Real.sq_sqrt (h false),Real.sq_sqrt (h true),
    Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val = 0 ∨ i.val+1 = n
  · simp [need,h,mul_assoc]
  simp [need,h,mul_assoc]

def raw (P : Panel) : ℝ := (((P.last[0]?).getD 0 : ℤ) : ℝ) / MovingPanels.D

theorem allowance {a b : ℤ} (h : checked P n a b = true) :
    raw P + 1e-6 < (2.64:ℝ)^2 := by
  simp only [checked,Bool.and_eq_true,extraTest,decide_eq_true_eq] at h
  have hh : 1000000*(((P.last[0]?).getD 0 : ℤ) : ℝ) + MovingPanels.D < 6969600*(MovingPanels.D:ℝ) := by
    exact_mod_cast h.2.2.2.2.1
  unfold raw
  rw [←lt_sub_iff_add_lt,div_lt_iff₀ D_positive]
  linarith only [hh]

/-- A record associates its proved matrix and lift bounds with the cut family. -/
structure Entry (n : ℕ) (s : Bool) (P : Panel) (ρ di dout dw : ℝ) : Prop where
  count : n = if s then 8 else 11
  less : dw < 0.04
  limit : raw P + 1e-6 < (2.64:ℝ)^2
  coeffs : ∀ f l v : Fin n → ℝ, (∀ i, 0 ≤ f i) → (∀ i, 0 ≤ l i) →
    (∀ i, ρ*f i ≤ l i^2) →
    debit di dout f v ≤ form (MovingPanels.lower P) (magnitude l v) -
      form (MovingPanels.upper P) (magnitude l v) / (0.04-dw)

theorem Entry.twelve (k : Fin 32) :
    Entry 8 true (MovingPanels.twelve k) 0.90 0.020 0.063 0.008 := by
  refine ⟨rfl,by norm_num,allowance (check_twelve k),?_⟩
  rw [show (0.04:ℝ)-0.008 = 0.032 by norm_num]
  exact panel_twelve_bound k

theorem Entry.wide (k : Fin 4) :
    Entry 11 false (MovingPanels.thirteen k) 0.90 0.020 0.063 0.008 := by
  refine ⟨rfl,by norm_num,allowance (check_thirteen k),?_⟩
  rw [show (0.04:ℝ)-0.008 = 0.032 by norm_num]
  exact panel_thirteen_bound k

theorem Entry.central :
    Entry 11 false panel_local_0 0.90 0.020 0.063 0.008 := by
  refine ⟨rfl,by norm_num,allowance valid_local_0,?_⟩
  rw [show (0.04:ℝ)-0.008 = 0.032 by norm_num]
  exact panel_local_bound 0

theorem Entry.strong :
    Entry 11 false panel_local_0 0.995 0.060 0.085 0.020 := by
  refine ⟨rfl,by norm_num,allowance valid_local_0,?_⟩
  rw [show (0.04:ℝ)-0.020 = 0.020 by norm_num]
  exact bounds_local

theorem Entry.weight (e : Entry n s P ρ di dout dw) (hl : ∀ i, 0 ≤ l i)
    (hs : ∀ i, ρ * dens p (c i) ≤ l i ^ 2) (v : Fin n → ℝ) :
    di*contribution p c v false ^ 2 + dout*contribution p c v true ^ 2 ≤
      form (MovingPanels.lower P) (magnitude l v) -
      form (MovingPanels.upper P) (magnitude l v) / (0.04-dw) := by
  rw [← parts]
  exact e.coeffs _ _ _ (fun _ => gaussianPDFReal_nonneg ..) hl hs

def rows (A : ℝ → Fin n → ℝ) (x : ℝ) := ∑ i, A x i ^ 2

/-- A contains the signed lift columns divided by their panel scales.
    The quadrature inclusion here concerns the sum of squared columns,
    independently of the cut velocity. -/
theorem lift_bound (e : Entry n s P ρ di dout dw)
    (hs : ∀ i, l i ^ 2 ≤ 1.12 * dens p (c i))
    (hv : (∑ i, dens p (c i)*(v i)^2) = V^2)
    {q : ℝ → ℝ} (hq : MemLp q 2 (mu p L))
    (A : ℝ → Fin n → ℝ)
    (ha : Integrable (rows A) (mu p L))
    (he : ∀ᵐ x ∂mu p L, q x = ∑ i, A x i*(l i * v i))
    (hr : (∫ x, rows A x ∂mu p L) ≤ raw P + 1e-6) :
    (∫ x, q x ^ 2 ∂mu p L) ≤ (2.8*V)^2 := by
  let w := fun i => l i * v i
  have hb : (∑ i, w i^2) ≤ 1.12*V^2 := by
    rw [←hv,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [show w i = l i*v i from rfl,mul_pow,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hs i) (sq_nonneg _)
  have h : (∫ x, q x ^ 2 ∂mu p L) ≤
      (∫ x, rows A x * (1.12*V^2) ∂mu p L) := by
    apply integral_mono_ae hq.integrable_sq (ha.mul_const _)
    filter_upwards [he] with x hx
    rw [hx]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A x) w).trans
      (mul_le_mul_of_nonneg_left hb (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [integral_mul_const] at h
  have hh := mul_le_mul_of_nonneg_right (hr.trans e.limit.le)
    (show 0 ≤ (1.12:ℝ)*V^2 by positivity)
  linarith only [h,hh,sq_nonneg V]


variable {m : ℕ} {C : Fin (m+1) → V13.Flow.Cell} {sel : Fin n → Fin m}

/-- Evaluations of the labels at the moved and nominal partitions. -/
structure Values where
  endSignal : ℝ → ℝ
  q : ℝ → ℝ → ℝ
  G₀ : ℝ → ℝ → ℝ

/-- The remaining split-integral identities concern the same piecewise
    functions in the unlabelled and labelled coordinates. -/
structure Realizes (p : Parameters) (L : ℝ) (c v : Fin n → ℝ)
    (C : Fin (m+1) → V13.Flow.Cell) (F : Values) : Prop where
  measurable : Measurable F.endSignal
  bounded : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc (-L) L, |F.endSignal x| ≤ K
  velocity : ∀ t ∈ Icc (0:ℝ) 1, MemLp (F.q t) 2 (mu p L)
  initial : ∀ t ∈ Icc (0:ℝ) 1, MemLp (F.G₀ t) 2 (mu p L)
  off : ∀ t ∈ Icc (0:ℝ) 1, ∀ᵐ x ∂mu p L, x ∉ swept c v t → F.G₀ t x = F.G₀ 0 x
  lifted : ∀ t ∈ Icc (0:ℝ) 1,
    V13.Flow.fieldNorm C (dens p) t (V13.Flow.fieldQ C) =
      Real.sqrt (∫ x, F.q t x ^ 2 ∂mu p L)
  origin : ∀ t ∈ Icc (0:ℝ) 1,
    V13.Flow.fieldNorm C (dens p) t (V13.Flow.Gfield C (dens p) 0.04 0) =
      Real.sqrt (∫ x, F.G₀ t x ^ 2 ∂mu p L)
  terminal : V13.Flow.fieldNorm C (dens p) 1 (V13.Flow.Gfield C (dens p) 0.04 1) =
    Real.sqrt (∫ x, gradient (mu p L) id F.endSignal 0 0.04 x ^ 2 ∂mu p L)
  cost : V13.Flow.fitted C (dens p) 0.04 1 = fittedJ (mu p L) 0.04 F.endSignal

/-- The three remaining integrations are the positive sum of squared lift
    columns, the mixed score and the terminal response Gram norm. -/
structure Enclosure (p : Parameters) (L : ℝ) (P : Panel) (v l : Fin n → ℝ)
    (C : Fin (m+1) → V13.Flow.Cell) (F : Values) : Prop where
  columns : ∀ t ∈ Icc (0:ℝ) 1, ∃ A : ℝ → Fin n → ℝ, Integrable (rows A) (mu p L) ∧
    (∀ᵐ x ∂mu p L, F.q t x = ∑ i, A x i*(l i*v i)) ∧
    (∫ x, rows A x ∂mu p L) ≤ raw P + 1e-6
  mixed : ∀ t ∈ Ioo (0:ℝ) 1, ∀ a ∈ Ioo (0:ℝ) t,
    form (MovingPanels.lower P) (magnitude l v) ≤ V13.Flow.gram C (dens p) 0.04 t a
  gram : ∀ a ∈ Icc (0:ℝ) 1,
    V13.Flow.fieldNorm C (dens p) 1 (V13.Flow.gfield C (dens p) 0.04 a)^2 ≤
      form (MovingPanels.upper P) (magnitude l v)

structure Initial (p : Parameters) (L : ℝ) (c v : Fin n → ℝ)
    (C : Fin (m+1) → V13.Flow.Cell) (sel : Fin n → Fin m)
    (F : Values) (η ζ β : ℝ) : Prop where
  err : (∫ x, F.G₀ 0 x ^ 2 ∂mu p L) ≤ η^2
  trace : (∑ i, dens p (c i)*(contrast p C sel i)^2) ≤ ζ^2
  strip : ∀ t ∈ Icc (0:ℝ) 1, ∀ᵐ x ∂mu p L, x ∈ swept c v t → |F.G₀ t x| ≤ β

variable {F : Values}

def target (p : Parameters) (L : ℝ) (c v : Fin n → ℝ)
    (C : Fin (m+1) → V13.Flow.Cell) (F : Values)
    (η ζ β V di dout dw d : ℝ) (T : ℝ → ℝ) :=
  let W := norm p L F.endSignal T
  let A := error η β V
  V13.Flow.fitted C (dens p) 0.04 0 + di*contribution p c v false ^ 2 +
    dout*contribution p c v true ^ 2 + dw*W^2 - 5.6*A*V - 2*A*W - d*ζ*V

/-- Reduction of mov6 for an arbitrary candidate. Derivatives of the
    posterior and moving-boundary terms are supplied by the actual Flow lemmas. -/
theorem reduction (hp : p.σ = 5) (hL : 0 < L)
    (e : Entry n s P ρ di dout dw) (b : Box s c v)
    (hl : ∀ i, 0 ≤ l i)
    (hs : ∀ i, ρ*dens p (c i) ≤ l i^2)
    (hu : ∀ i, l i^2 ≤ 1.12*dens p (c i))
    (hV : 0 ≤ V) (hv : (∑ i, dens p (c i)*(v i)^2) = V^2)
    (hz : 0 ≤ ζ) (r : Grid C sel c v)
    (R : Realizes p L c v C F) (Q : Enclosure p L P v l C F)
    (I : Initial p L c v C sel F η ζ β) :
    (∀ t ∈ Icc (0:ℝ) 1, V13.Flow.fieldNorm C (dens p) t (V13.Flow.fieldQ C) ≤ 2.8*V) ∧
    ∀ T : ℝ → ℝ, Measurable T →
      (∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc (-L) L, |T x| ≤ K) →
      Curved p L F.endSignal T →
      target p L c v C F η ζ β V di dout dw (dc s) T ≤ fittedJ (mu p L) 0.04 T := by
  let A := error η β V
  let B := form (MovingPanels.lower P) (magnitude l v)
  let M := form (MovingPanels.upper P) (magnitude l v)
  have lift (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      V13.Flow.fieldNorm C (dens p) t (V13.Flow.fieldQ C) ≤ 2.8*V := by
    rw [R.lifted t ht]
    obtain ⟨Y,hY,hy,hsq⟩ := Q.columns t ht
    exact Real.sqrt_le_iff.mpr ⟨by positivity,
      lift_bound e hu hv (R.velocity t ht) Y hY hy hsq⟩
  refine ⟨lift,?_⟩
  have init (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      V13.Flow.fieldNorm C (dens p) t (V13.Flow.Gfield C (dens p) 0.04 0) ≤ A := by
    rw [R.origin t ht]
    refine Real.sqrt_le_iff.mpr ⟨Real.sqrt_nonneg _,?_⟩
    apply extended hp b ht hV hv (R.initial 0 (by norm_num)).integrable_sq
      (R.initial t ht).integrable_sq I.err
    filter_upwards [R.off t ht,I.strip t ht] with x hx hy
    exact ⟨hx,hy⟩
  obtain ⟨hj,hM,hscore⟩ := integrated hp r b hV hv hz I.trace lift init Q.mixed Q.gram
  intro T hT ht hc
  have hw' : 0 ≤ norm p L F.endSignal T := Real.sqrt_nonneg _
  have hfix := fixed hL R.measurable hT R.bounded ht p
  rw [← R.terminal] at hfix
  have hfin : -2*(A+Real.sqrt M)*norm p L F.endSignal T ≤
      deriv (path p L F.endSignal T) 0 := by
    unfold M
    linarith only [hfix,mul_le_mul_of_nonneg_right hscore hw']
  have hj' : V13.Flow.fitted C (dens p) 0.04 0 + B - 5.6*A*V -dc s*ζ*V ≤
      path p L F.endSignal T 0 := by
    rw [path,show along F.endSignal T 0 = F.endSignal by ext;simp [along]]
    rw [R.cost] at hj
    exact hj
  have h := Variation.moving_gram hc e.less (Real.sq_sqrt hM).le
    (e.weight hl hs v) hj' hfin
  rw [path,show along F.endSignal T 1 = T by ext;simp [along]] at h
  exact h

end Wits.Gaussian.V14.Outer.Debit.Moving

end
end

-- V14NewGramAbstractRows
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving
open Central Parameters V13.FixedPath
set_option maxHeartbeats 12500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {n : ℕ} {s : Bool} {c v : Fin n → ℝ}
    {η ζ β V t L : ℝ}

open Rows
variable {m : ℕ} {C : Fin (m+1) → V13.Flow.Cell} {sel : Fin n → Fin m}
    {B : ℝ → Fin (m+2) → ℝ} {x : ℝ}

def assemble (b : Fin (m+2) → ℝ) (H : Fin (m+1) → ℝ → ℝ) (x : ℝ) :=
  ∑ i : Fin (m+1), (Ioc (b i.castSucc) (b i.succ)).indicator (H i) x

def signal (C : Fin (m+1) → V13.Flow.Cell) (B : ℝ → Fin (m+2) → ℝ) (t : ℝ) :=
  assemble (B t) (fun i => V13.Flow.val (C i) t)

def values (p : Parameters) (C : Fin (m+1) → V13.Flow.Cell)
    (B : ℝ → Fin (m+2) → ℝ) : Values where
  endSignal := signal C B 1
  q t := assemble (B t) (V13.Flow.fieldQ C)
  G₀ t := assemble (B t) (V13.Flow.Gfield C (dens p) 0.04 0)

theorem one_cell (r : Grid C sel c v) (b : Partition L C B)
    (ht : t ∈ Icc (0:ℝ) 1) {i : Fin (m+1)}
    (hx : x ∈ Ioc (B t i.castSucc) (B t i.succ)) (H : Fin (m+1) → ℝ → ℝ) :
    assemble (B t) H x = H i x := by
  have hm := ascending r b ht
  unfold assemble
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),indicator_of_mem hx]
  intro j _ hji
  apply indicator_of_notMem
  intro h
  rcases lt_or_gt_of_ne hji with hlt|hlt
  · have he : B t j.succ ≤ B t i.castSucc := hm (show j.val+1 ≤ i.val from hlt)
    exact not_le_of_gt hx.1 (h.2.trans he)
  have he : B t i.succ ≤ B t j.castSucc := hm (show i.val+1 ≤ j.val from hlt)
  exact not_le_of_gt h.1 (hx.2.trans he)

theorem unchanged (r : Grid C sel c v) (b : Partition L C B)
    (hx : x ∉ swept c v t) (i : Fin (m+2)) : x ≤ B t i ↔ x ≤ B 0 i := by
  refine Fin.lastCases (motive:=fun j => x ≤ B t j ↔ x ≤ B 0 j) ?_ (fun k => ?_) i
  · (try dsimp only); rw [b.stop,b.stop]
  · (try dsimp only); rw [b.left,b.left]
    refine Fin.cases (motive:=fun i => x ≤ V13.Flow.left (C i) t ↔ x ≤ V13.Flow.left (C i) 0)
      ?_ (fun j => ?_) k
    · simp only [V13.Flow.left,V13.Flow.cut,r.join.start,mul_zero,add_zero]
    · by_cases h : ∃ k, sel k = j
      · obtain ⟨k,rfl⟩ := h
        have hh : x ∉ strip c v t k := fun h => hx (mem_iUnion.mpr ⟨k,h⟩)
        simp only [V13.Flow.left,V13.Flow.cut,r.base k,r.dir k,zero_mul,add_zero]
        constructor
        · intro hi
          exact le_of_not_gt fun h => hh
            ⟨lt_of_le_of_lt (min_le_left _ _) h,hi.trans (le_max_right _ _)⟩
        intro hi
        exact le_of_not_gt fun h => hh
          ⟨lt_of_le_of_lt (min_le_right _ _) h,hi.trans (le_max_left _ _)⟩
      have hv : (C j.succ).vl = 0 := r.pin j (not_exists.mp h)
      simp only [V13.Flow.left,V13.Flow.cut,hv,mul_zero,add_zero]

theorem same_piece (r : Grid C sel c v) (b : Partition L C B)
    (hx : x ∉ swept c v t) (H : Fin (m+1) → ℝ → ℝ) :
    assemble (B t) H x = assemble (B 0) H x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : x ∈ Ioc (B t i.castSucc) (B t i.succ) ↔ x ∈ Ioc (B 0 i.castSucc) (B 0 i.succ) :=
    and_congr (by rw [←not_le,←not_le,unchanged r b hx]) (unchanged r b hx _)
  simp only [indicator_apply,h]

theorem meas (b : Fin (m+2) → ℝ) {H : Fin (m+1) → ℝ → ℝ} (h : ∀ i, Continuous (H i)) :
    Measurable (assemble b H) :=
  Finset.measurable_sum _ fun i _ => (h i).measurable.indicator measurableSet_Ioc

theorem bounded (b : Fin (m+2) → ℝ) {H : Fin (m+1) → ℝ → ℝ}
    (h : ∀ i, Continuous (H i)) (L : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc (-L) L, |assemble b H x| ≤ K := by
  have hh (i) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc (-L) L, |H i x| ≤ K := by
    obtain ⟨w,hw⟩ := (isCompact_Icc (a:=-L) (b:=L)).exists_bound_of_continuousOn
      (h i).continuousOn
    refine ⟨max w 0,le_max_right _ _,fun x hx => ?_⟩
    rw [←Real.norm_eq_abs]
    exact (hw x hx).trans (le_max_left _ _)
  choose K hK hbound using hh
  refine ⟨∑ i, K i,Finset.sum_nonneg fun i _ => hK i,fun x hx => ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [indicator]
  split
  · exact hbound _ x hx
  simpa only [abs_zero] using hK i

theorem lp (p : Parameters) (L : ℝ) (b : Fin (m+2) → ℝ)
    {H : Fin (m+1) → ℝ → ℝ} (h : ∀ i, Continuous (H i)) :
    MemLp (assemble b H) 2 (mu p L) := by
  obtain ⟨K,_,hk⟩ := bounded b h L
  apply (memLp_two_iff_integrable_sq (meas b h).aestronglyMeasurable).mpr
  refine (integrable_const (K^2)).mono'
    ((meas b h).pow_const (2:ℕ)).aestronglyMeasurable ?_
  have h0 : ∀ᵐ x ∂mu p L, x ∈ Icc (-L) L := ae_restrict_mem measurableSet_Icc
  filter_upwards [h0] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq' (abs_le.mp (hk x hx)).1 (abs_le.mp (hk x hx)).2

theorem split (r : Grid C sel c v) (b : Partition L C B)
    (ht : t ∈ Icc (0:ℝ) 1) (g : ℝ → ℝ) (H : Fin (m+1) → ℝ → ℝ)
    (hi : Integrable g (mu p L))
    (he : ∀ i : Fin (m+1), ∀ x ∈ Ioc (B t i.castSucc) (B t i.succ), g x = H i x) :
    (∫ x, g x ∂mu p L) = ∑ i, ∫ x in V13.Flow.left (C i) t..V13.Flow.right (C i) t,
      H i x * dens p x := by
  have hm := ascending r b ht
  have hl (i : Fin (m+1)) : B t i.castSucc ≤ B t i.succ :=
    hm (show i.val ≤ i.val+1 from Nat.le_succ _)
  let ν := fun i : Fin (m+1) => cellLaw p (B t i.castSucc) (B t i.succ)
  have hd : mu p L = ∑ i, ν i := split_closed p (B t) hl (b.start t) (b.stop t)
  have hle (i : Fin (m+1)) : ν i ≤ mu p L := by
    apply Measure.restrict_mono _ le_rfl
    intro x hx
    have h0 := hm (Fin.zero_le i.castSucc)
    have h1 := hm (Fin.le_last i.succ)
    rw [b.start] at h0
    rw [b.stop] at h1
    exact ⟨h0.trans hx.1.le,hx.2.trans h1⟩
  rw [hd,integral_finsetSum_measure (fun i _ => hi.mono_measure (hle i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← b.left,← b.right,←integrate_density p (H i) (hl i)]
  exact integral_congr_ae ((cell_ae p _ _).mono fun x hx => he i x (Ioo_subset_Ioc_self hx))

theorem norm_label (r : Grid C sel c v) (b : Partition L C B)
    (ht : t ∈ Icc (0:ℝ) 1) {H : Fin (m+1) → ℝ → ℝ} (h : ∀ i, Continuous (H i)) :
    V13.Flow.fieldNorm C (dens p) t H =
      Real.sqrt (∫ x, assemble (B t) H x ^ 2 ∂mu p L) := by
  apply congrArg Real.sqrt
  symm
  exact split r b ht _ (fun i x => H i x*H i x) (lp p L (B t) h).integrable_sq
    (fun i x hx => by rw [one_cell r b ht hx,sq])

theorem cell_cont (C : Fin (m+1) → V13.Flow.Cell) (t : ℝ) (i : Fin (m+1)) :
    Continuous (V13.Flow.val (C i) t) := (C i).hu.add continuous_const

theorem signal_data (p : Parameters) (hL : 0 < L) (C : Fin (m+1) → V13.Flow.Cell)
    (B : ℝ → Fin (m+2) → ℝ) (t : ℝ) :
    ∃ H : ℝ, Data (mu p L) (signal C B t) 0 H := by
  have hn : mu p L ≠ 0 := by
    have h := Outer.interval_mass_pos p (show -L < L by linarith)
    have hh := h.trans_le (measureReal_mono Ioc_subset_Icc_self)
    intro he
    have := congrArg (fun μ : Measure ℝ => μ.real univ) he
    simp [mu,Measure.real] at this
    unfold Measure.real at hh
    exact hh.ne' this
  obtain ⟨K,hK,hb⟩ := bounded (B t) (cell_cont C t) L
  have hs : ∀ᵐ x ∂mu p L, x ∈ Icc (-L) L := ae_restrict_mem measurableSet_Icc
  refine ⟨1+K,hn,by linarith,meas (B t) (cell_cont C t),measurable_const,?_⟩
  filter_upwards [hs] with x hx
  refine ⟨(hb _ hx).trans (by linarith),?_⟩
  simp only [Pi.zero_apply,abs_zero]
  linarith

theorem expected (hL : 0 < L) (r : Grid C sel c v) (b : Partition L C B)
    (ht : t ∈ Icc (0:ℝ) 1) (p : Parameters) (F : ℝ → ℝ) (hf : Continuous F) :
    (∫ x, F (signal C B t x) ∂mu p L) =
      ∑ i, ∫ x in V13.Flow.left (C i) t..V13.Flow.right (C i) t,
        F (V13.Flow.val (C i) t x) * dens p x := by
  obtain ⟨_,h⟩ := signal_data p hL C B t
  refine split r b ht _ (fun i x => F (V13.Flow.val (C i) t x))
    (average_integrable h (F:=fun z => F z.1) (hf.comp continuous_fst)) ?_
  intro i x hx
  exact congrArg F (one_cell r b ht hx _)

theorem posterior (hL : 0 < L) (r : Grid C sel c v) (b : Partition L C B)
    (ht : t ∈ Icc (0:ℝ) 1) (p : Parameters) :
    V13.FixedPath.post (mu p L) (signal C B t) 0 0 = V13.Flow.postAt C (dens p) t := by
  funext y
  have h₁ := expected hL r b ht p (fun u => u * V13.Flow.gauss (y-u))
    (by unfold V13.Flow.gauss; fun_prop)
  have h₀ := expected hL r b ht p (fun u => V13.Flow.gauss (y-u))
    (by unfold V13.Flow.gauss; fun_prop)
  simp only [V13.FixedPath.post,avg,V13.FixedPath.mass,V13.FixedPath.factor,bell,atTime,
    V13.FixedPath.position,zero_mul,add_zero,sub_zero,V13.Flow.postAt,V13.Flow.receiver,
    V13.Flow.total,V13.Flow.linear,V13.Flow.slab,V13.Flow.inside,V13.Flow.density,
    V13.Flow.zed,mul_zero,h₁,h₀,mul_assoc]

theorem agrees (hL : 0 < L) (r : Grid C sel c v) (b : Partition L C B)
    (ht : t ∈ Icc (0:ℝ) 1) (p : Parameters) :
    V13.Flow.fitted C (dens p) 0.04 t = fittedJ (mu p L) 0.04 (signal C B t) := by
  let U := signal C B t
  obtain ⟨H,hd⟩ := signal_data p hL C B t
  have hs : ∀ᵐ x ∂mu p L, x ∈ Icc (-L) L := ae_restrict_mem measurableSet_Icc
  have hi : Integrable (fun x => 0.04*(U x-x)^2) (mu p L) := by
    have he := effort_data hd hL.le (hs.mono fun _ h => abs_le.mpr h)
    exact average_integrable he (F:=fun z => 0.04*z.1^2) (by fun_prop)
  have hx := split r b ht _ (fun i x => 0.04*(V13.Flow.val (C i) t x-x)^2) hi
    (fun i x h => by rw [show U x = V13.Flow.val (C i) t x from one_cell r b ht h _])
  have hh := congrFun (fittedJ_eq hd 0.04) 0
  have he : current (signal C B t) 0 0 = signal C B t := by
    funext x
    simp only [current,atTime,V13.FixedPath.position,zero_mul,add_zero]
  rw [he] at hh
  symm
  rw [hh,V13.Flow.fitted]
  simp only [paymentCost,penalty,mmse,V13.FixedPath.fit,avg,V13.FixedPath.cost,bell,
    atTime,V13.FixedPath.position,zero_mul,add_zero,id_eq]
  apply congrArg₂ (·+·)
  · exact hx
  unfold V13.Flow.estimation
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  rw [posterior hL r b ht p]
  have hw := expected hL r b ht p
    (fun u => (u-V13.Flow.postAt C (dens p) t y)^2 * V13.Flow.gauss (y-u))
    (by unfold V13.Flow.gauss;fun_prop)
  simpa only [V13.Flow.best,V13.Flow.square,V13.Flow.slab,V13.Flow.loss,V13.Flow.density,
    V13.Flow.zed,V13.Flow.postAt,mul_zero,add_zero,mul_assoc,U] using hw

theorem realize (hp : p.σ = 5) (hL : 0 < L) (r : Grid C sel c v) (b : Partition L C B) :
    Realizes p L c v C (values p C B) := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hpos (x : ℝ) : 0 < dens p x := gaussianPDFReal_pos _ _ _ p.Vpos
  have hg := V13.Flow.field_cont (continuous_dens hp) hpos (r.ordered 0 h0) 0.04
  have hq (i) : Continuous (V13.Flow.fieldQ C i) := continuous_const
  refine ⟨meas _ (cell_cont C 1),bounded _ (cell_cont C 1) L,
    fun t _ => lp p L (B t) hq,fun t _ => lp p L (B t) hg,
    fun t _ => .of_forall fun _ hx => same_piece r b hx _,
    fun t ht => norm_label r b ht hq,fun t ht => norm_label r b ht hg,?_,
    agrees hL r b h1 p⟩
  obtain ⟨H,hd⟩ := signal_data p hL C B 1
  have hs : ∀ᵐ x ∂mu p L, x ∈ Icc (-L) L := ae_restrict_mem measurableSet_Icc
  have hi := gradient_square hd (effort_data hd hL.le (hs.mono fun _ h => abs_le.mpr h)) 0.04
  apply congrArg Real.sqrt
  symm
  let G := V13.Flow.Gfield C (dens p) 0.04 1
  refine split r b h1 _ (fun i x => G i x * G i x) hi ?_
  intro i x hx
  have he : signal C B 1 x = V13.Flow.val (C i) 1 x := one_cell r b h1 hx _
  simp only [values,gradient,id_eq,posterior hL r b h1 p,he,G,V13.Flow.Gfield,sq]

theorem canonical_rows (hp : p.σ = 5) (hL : 0 < L) (r : Grid C sel c v)
    (h₀ : (C 0).l = -L) (h₁ : (C (Fin.last m)).r = L) :
    Realizes p L c v C (values p C (edges C)) :=
  realize hp hL r (partition r h₀ h₁)

end Wits.Gaussian.V14.Outer.Debit.Moving

end
end

-- V14NewGramAbstractPoint
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving
open Central Parameters V13.FixedPath
set_option maxHeartbeats 12500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {n : ℕ} {s : Bool} {c v : Fin n → ℝ}
    {η ζ β V t L : ℝ}

open MovingPanels
variable {m : ℕ} {C : Fin (m+1) → V13.Flow.Cell} {sel : Fin n → Fin m}
    {B : ℝ → Fin (m+2) → ℝ} {x : ℝ} {i : Fin (m+1)}

/-- A point lying in both copies of the same cell does not belong
    to any moving-cut strip. -/
theorem untouched (r : Grid C sel c v) (b : Partition L C B)
    (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Ioc (B t i.castSucc) (B t i.succ))
    (hx₀ : x ∈ Ioc (B 0 i.castSucc) (B 0 i.succ)) : x ∉ swept c v t := by
  intro h
  obtain ⟨k,hk⟩ := mem_iUnion.mp h
  let j := (sel k).succ.castSucc
  have e (a : ℝ) : B a j = c k+a*v k := by
    rw [show j = (sel k).succ.castSucc from rfl,b.left,V13.Flow.left,V13.Flow.cut,r.base,r.dir]
  have e₀ : B 0 j = c k := by rw [e,zero_mul,add_zero]
  have hm := ascending r b ht
  have hm₀ := ascending r b (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
  change x ∈ Ioc (min (c k) (c k+t*v k)) (max (c k) (c k+t*v k)) at hk
  rw [←e t,←e₀] at hk
  rcases le_or_gt j i.castSucc with hij|hij
  · exact (not_le_of_gt (max_lt ((hm₀ hij).trans_lt hx₀.1) ((hm hij).trans_lt hx.1))) hk.2
  have hji : i.succ ≤ j := hij
  exact (not_le_of_gt hk.1) (le_min (hx₀.2.trans (hm₀ hji)) (hx.2.trans (hm hji)))

theorem outside (b : Fin (m+2) → ℝ) (H : Fin (m+1) → ℝ → ℝ)
    (hx : ¬∃ i : Fin (m+1), x ∈ Ioc (b i.castSucc) (b i.succ)) :
    assemble b H x = 0 :=
  Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun h => hx ⟨i,h⟩) _

theorem initial (hp : p.σ = 5) (hL : 0 < L) (r : Grid C sel c v) (b : Partition L C B)
    (hβ : 0 ≤ β)
    (hη : V13.Flow.fieldNorm C (dens p) 0 (V13.Flow.Gfield C (dens p) 0.04 0) ≤ η)
    (hζ : (∑ j, dens p (c j)*(contrast p C sel j)^2) ≤ ζ^2)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ i : Fin (m+1),
      ∀ x ∈ Icc (B t i.castSucc) (B t i.succ) \ Icc (B 0 i.castSucc) (B 0 i.succ),
        |V13.Flow.Gfield C (dens p) 0.04 0 i x| ≤ β) :
    Initial p L c v C sel (values p C B) η ζ β := by
  refine ⟨?_,hζ,?_⟩
  · rw [(realize hp hL r b).origin 0 (by norm_num)] at hη
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hη 2
    rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq
    exact hsq
  intro t ht
  have hae : ∀ᵐ x ∂mu p L, ∀ j, x ≠ B 0 j := by
    apply ae_all_iff.mpr
    intro j
    have hh : ∀ᵐ x ∂p.source, x ≠ B 0 j := by simp [ae_iff]
    exact hh.filter_mono ae_restrict_le
  filter_upwards [hae] with x hx
  intro hs
  change |assemble (B t) (V13.Flow.Gfield C (dens p) 0.04 0) x| ≤ β
  by_cases hmem : ∃ i : Fin (m+1), x ∈ Ioc (B t i.castSucc) (B t i.succ)
  · obtain ⟨i,hi⟩ := hmem
    rw [one_cell r b ht hi]
    apply h t ht i x
    refine ⟨Ioc_subset_Icc_self hi,fun hu => ?_⟩
    exact untouched r b ht hi ⟨lt_of_le_of_ne hu.1 (hx _).symm,hu.2⟩ hs
  rw [outside _ _ hmem,abs_zero]
  exact hβ

def normalized (B : ℝ → Fin (m+2) → ℝ) (A : Fin (m+1) → Fin n → ℝ)
    (l : Fin n → ℝ) (t x : ℝ) (j : Fin n) :=
  assemble (B t) (fun i _ => A i j / l j) x

theorem column_identity (r : Grid C sel c v) (b : Partition L C B)
    (ht : t ∈ Icc (0:ℝ) 1) (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ)
    (hl : ∀ j, 0 < l j) (hq : ∀ i, (C i).q = ∑ j, A i j * v j) (x : ℝ) :
    assemble (B t) (V13.Flow.fieldQ C) x =
      ∑ j, normalized B A l t x j * (l j*v j) := by
  by_cases hmem : ∃ i : Fin (m+1), x ∈ Ioc (B t i.castSucc) (B t i.succ)
  · obtain ⟨i,hi⟩ := hmem
    rw [one_cell r b ht hi,V13.Flow.fieldQ,hq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [normalized,one_cell r b ht hi,←mul_assoc,div_mul_cancel₀ _ (hl j).ne']
  simp only [normalized,outside _ _ hmem,zero_mul,Finset.sum_const_zero]

theorem columns (p : Parameters) (L : ℝ) (B : ℝ → Fin (m+2) → ℝ)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ) (t : ℝ) :
    Integrable (rows (normalized B A l t)) (mu p L) := by
  apply integrable_finsetSum
  intro j _
  exact (lp p L (B t) (H:=fun i _ => A i j / l j) (fun _ => continuous_const)).integrable_sq

theorem columns_integral (r : Grid C sel c v) (b : Partition L C B)
    (ht : t ∈ Icc (0:ℝ) 1) (p : Parameters) (A : Fin (m+1) → Fin n → ℝ)
    (l : Fin n → ℝ) :
    (∫ x, rows (normalized B A l t) x ∂mu p L) =
      ∑ i, ∫ x in V13.Flow.left (C i) t..V13.Flow.right (C i) t,
        (∑ j, (A i j/l j)^2)*dens p x := by
  refine split r b ht _ (fun i _ => ∑ j, (A i j/l j)^2) (columns p L B A l t) ?_
  intro i x hx
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [normalized,one_cell r b ht hx]

end Wits.Gaussian.V14.Outer.Debit.Moving

end
end

-- V14NewGramAbstractBox
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Zone
open Central Parameters MovingPanels
set_option maxHeartbeats 18000000
set_option maxRecDepth 28000
set_option Elab.async false
variable {p : Parameters} {t x : ℝ} {a : Axis} {d l r m u R : ℤ} {C : List ℤ}

/-- The leading linear term keeps its panel sign. Higher Chebyshev terms
    use the exact axis majorant. All endpoint integers are in units of 1e-4. -/
def bracket (a : Axis) (d l r m u : ℤ) (C : List ℤ) :=
  decide (C.tail.tail.length+2 ≤ a.depth+1 ∧ 0 ≤ c1 C ∧
    m*d*a.scale*scale + 10000*d*(summed a Int.natAbs 2 C.tail.tail:ℤ) ≤
      10000*(d*c0 C+l*c1 C)*a.scale ∧
    10000*(d*c0 C+r*c1 C)*a.scale + 10000*d*(summed a Int.natAbs 2 C.tail.tail:ℤ) ≤
      u*d*a.scale*scale)

theorem bracket_sound (hd : 0 < a.d) (ha : 1 ≤ a.value) (ht : |t| ≤ a.value)
    (hd' : 0 < d) (hx : (l:ℝ)/d ≤ t) (hy : t ≤ (r:ℝ)/d)
    (h : bracket a d l r m u C = true) :
    (m:ℝ)/10000 ≤ curve C t ∧ curve C t ≤ (u:ℝ)/10000 := by
  simp only [bracket,decide_eq_true_eq] at h
  obtain ⟨hn,hc,h₁,h₂⟩ := h
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hp : 0 < (a.scale:ℝ) := by unfold Axis.scale;positivity
  have hh : 0 < (d:ℝ) := by exact_mod_cast hd'
  have hm : 0 ≤ ordinate (c1 C) :=
    div_nonneg (by exact_mod_cast hc) hs.le
  have hb := abs_le.mp (evaluate_bound hd ha ht (fun c _ => ordinate_le c) hn)
  rw [curve_split]
  constructor
  · refine le_trans ?_ (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hx hm)) hb.1)
    have hz := (Int.cast_le (R:=ℝ)).mpr h₁
    push_cast at hz
    unfold ordinate
    rw [Nat.cast_mul]
    field_simp
    (field_simp; grind)
  refine le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hy hm)) hb.2) ?_
  have hz := (Int.cast_le (R:=ℝ)).mpr h₂
  push_cast at hz
  unfold ordinate
  rw [Nat.cast_mul]
  field_simp
  grind

def signed (a : Axis) (d l r m u : ℤ) (C : List ℤ) :=
  bracket a d l r m u C || bracket a d l r (-u) (-m) C

theorem signed_sound (hd : 0 < a.d) (ha : 1 ≤ a.value) (ht : |t| ≤ a.value)
    (hd' : 0 < d) (hx : (l:ℝ)/d ≤ t) (hy : t ≤ (r:ℝ)/d)
    (hm : 0 ≤ m) (h : signed a d l r m u C = true) :
    (m:ℝ)/10000 ≤ |curve C t| ∧ |curve C t| ≤ (u:ℝ)/10000 := by
  have hp : 0 ≤ (m:ℝ) := by exact_mod_cast hm
  simp only [signed,Bool.or_eq_true] at h
  rcases h with h|h
  · have h' := bracket_sound hd ha ht hd' hx hy h
    rw [abs_of_nonneg ((show 0 ≤ (m:ℝ)/10000 by positivity).trans h'.1)]
    exact h'
  have h' := bracket_sound hd ha ht hd' hx hy h
  push_cast at h'
  rw [abs_of_nonpos (show curve C t ≤ 0 by linarith only [hp,h'.2])]
  constructor <;> linarith only [h'.1,h'.2]

def key (m : ℤ) : ℤ := m^2/2500
def back (u : ℤ) : ℤ := -(u^2)/10000

def ratios (m u R : ℤ) :=
  decide (0 ≤ m ∧ 0 < R ∧ 2500*key m ≤ m^2 ∧ 10000*back u ≤ -(u^2) ∧
    0 ≤ Gap.Lift.e (back u) ∧
    90*39895*1000000000000000*MovingPanels.D^2 < 50000000*R^2*Gap.Lift.e (key m) ∧
    50000000*R^2*1000000000000000^4 < 112*39894*MovingPanels.D^2*(Gap.Lift.e (back u))^4)

theorem high_scale (hp : p.σ = 5) (hx : |x| ≤ (u:ℝ)/10000)
    (hk : 10000*back u ≤ -(u^2)) (hb : 0 ≤ Gap.Lift.e (back u))
    (hr : 50000000*R^2*1000000000000000^4 < 112*39894*MovingPanels.D^2*(Gap.Lift.e (back u))^4) :
    ((R:ℝ)/MovingPanels.D)^2 < 1.12 * dens p x := by
  have hk' := (Int.cast_le (R:=ℝ)).mpr hk
  have hb' := (Int.cast_le (R:=ℝ)).mpr hb
  have hr' := (Int.cast_lt (R:=ℝ)).mpr hr
  push_cast at hk' hb' hr'
  have hd := D_positive
  have hu := pow_le_pow_left₀ (div_nonneg hb' (by norm_num : (0:ℝ) ≤ 1000000000000000))
    (Gap.Lift.down (back u)) 4
  rw [←Real.exp_nat_mul,div_pow] at hu
  push_cast at hu
  have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hh
  have h := hu.trans (Real.exp_le_exp.mpr (show (4:ℝ)*((back u:ℝ)/2000000) ≤ -(x^2)/50 by
    linarith only [hk',hh]))
  rw [dens_eq hp]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (mul_le_mul
    (show (0.39894:ℝ)/5 ≤ (Real.sqrt (2*Real.pi))⁻¹/5 by linarith only [Gap.Lift.normal_low])
    h (by positivity) (by positivity)) (by norm_num))
  rw [div_pow,←mul_div_assoc,←mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [hr']

theorem low_scale (hp : p.σ = 5) (hx : (m:ℝ)/10000 ≤ |x|)
    (hm : 0 ≤ m) (hk : 2500*key m ≤ m^2)
    (hr : 90*39895*1000000000000000*MovingPanels.D^2 < 50000000*R^2*Gap.Lift.e (key m)) :
    0.90 * dens p x < ((R:ℝ)/MovingPanels.D)^2 := by
  have hk' := (Int.cast_le (R:=ℝ)).mpr hk
  have hm' := (Int.cast_le (R:=ℝ)).mpr hm
  have hr' := (Int.cast_lt (R:=ℝ)).mpr hr
  push_cast at hk' hm' hr'
  have hd := D_positive
  have hu := pow_le_pow_left₀ (by positivity) hx 2
  rw [sq_abs] at hu
  have he : (Gap.Lift.e (key m):ℝ)/1000000000000000 ≤ Real.exp (x^2/50) := by
    refine (Gap.Lift.down _).trans (Real.exp_le_exp.mpr ?_)
    linarith only [hk',hu]
  have hl : 0.90*0.39895/5 < ((R:ℝ)/MovingPanels.D)^2*((Gap.Lift.e (key m):ℝ)/1000000000000000) := by
    rw [div_pow,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
    linarith only [hr']
  rw [dens_eq hp,neg_div,Real.exp_neg,←div_eq_mul_inv,←mul_div_assoc,div_lt_iff₀ (Real.exp_pos _)]
  exact lt_of_le_of_lt (by linarith only [Gap.Lift.normal_high]) (hl.trans_le
    (mul_le_mul_of_nonneg_left he (sq_nonneg _)))

def test (a : Axis) (d l r m u R : ℤ) (C : List ℤ) :=
  signed a d l r m u C && ratios m u R

theorem sound (hp : p.σ = 5) (hd : 0 < a.d) (ha : 1 ≤ a.value) (ht : |t| ≤ a.value)
    (hd' : 0 < d) (hx : (l:ℝ)/d ≤ t) (hy : t ≤ (r:ℝ)/d)
    (h : test a d l r m u R C = true) :
    (m:ℝ)/10000 ≤ |curve C t| ∧ |curve C t| ≤ (u:ℝ)/10000 ∧
    0 < (R:ℝ)/MovingPanels.D ∧ 0.90*dens p (curve C t) < ((R:ℝ)/MovingPanels.D)^2 ∧
    ((R:ℝ)/MovingPanels.D)^2 < 1.12*dens p (curve C t) := by
  simp only [test,ratios,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hs,hm,hr,hk,hu,hb,hlo,hhi⟩ := h
  obtain ⟨h₁,h₂⟩ := signed_sound hd ha ht hd' hx hy hm hs
  exact ⟨h₁,h₂,div_pos (by exact_mod_cast hr) D_positive,
    low_scale hp h₁ hm hk hlo,high_scale hp h₂ hu hb hhi⟩

end Wits.Gaussian.V14.Outer.Debit.Moving.Zone

end
end

-- V14NewGramAbstractPanels
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Zone
open Central Parameters MovingPanels
set_option maxHeartbeats 95000000
set_option maxRecDepth 40000
set_option Elab.async false

def arcs : Fin 32 → Fin 8 → ℤ × ℤ := ![
    ![(278591,280028), (203336,204653), (132585,133792), (64981,66096), (66036,67164), (133674,134904), (204487,205831), (279826,281290)],
    ![(277372,278809), (202193,203510), (131499,132705), (63926,65041), (67103,68231), (134786,136016), (205666,207010), (281090,282553)],
    ![(276152,277589), (201050,202367), (130412,131619), (62872,63987), (68171,69299), (135898,137128), (206845,208189), (282354,283817)],
    ![(274933,276370), (199907,201225), (129325,130532), (61817,62932), (69238,70366), (137010,138239), (208025,209368), (283618,285081)],
    ![(273713,275150), (198764,200082), (128239,129445), (60762,61877), (70306,71434), (138122,139351), (209204,210547), (284881,286345)],
    ![(272494,273931), (197621,198939), (127152,128359), (59707,60822), (71373,72501), (139234,140463), (210383,211727), (286145,287608)],
    ![(271274,272711), (196478,197796), (126066,127272), (58653,59768), (72441,73569), (140346,141575), (211562,212906), (287409,288872)],
    ![(270055,271492), (195335,196653), (124979,126186), (57598,58713), (73508,74636), (141458,142687), (212741,214085), (288673,290136)],
    ![(268835,270272), (194192,195510), (123892,125099), (56543,57658), (74576,75704), (142570,143799), (213920,215264), (289936,291400)],
    ![(267616,269053), (193049,194367), (122806,124012), (55488,56603), (75643,76771), (143681,144911), (215099,216443), (291200,292664)],
    ![(266396,267833), (191906,193224), (121719,122926), (54434,55549), (76711,77839), (144793,146023), (216278,217622), (292464,293927)],
    ![(265177,266614), (190763,192081), (120632,121839), (53379,54494), (77778,78906), (145905,147135), (217457,218801), (293728,295191)],
    ![(263957,265394), (189620,190938), (119546,120753), (52324,53439), (78846,79974), (147017,148247), (218636,219980), (294992,296455)],
    ![(262738,264175), (188478,189795), (118459,119666), (51269,52384), (79913,81041), (148129,149359), (219815,221159), (296255,297719)],
    ![(261518,262955), (187335,188652), (117373,118579), (50215,51330), (80981,82109), (149241,150471), (220994,222338), (297519,298982)],
    ![(260299,261736), (186192,187509), (116286,117493), (49160,50275), (82048,83176), (150353,151583), (222173,223517), (298783,300246)],
    ![(259079,260516), (185049,186366), (115199,116406), (48105,49220), (83116,84244), (151465,152695), (223352,224696), (300047,301510)],
    ![(257860,259296), (183906,185223), (114113,115319), (47050,48165), (84183,85311), (152577,153807), (224531,225875), (301310,302774)],
    ![(256640,258077), (182763,184080), (113026,114233), (45996,47111), (85251,86379), (153689,154918), (225710,227054), (302574,304037)],
    ![(255421,256857), (181620,182937), (111940,113146), (44941,46056), (86318,87446), (154801,156030), (226889,228233), (303838,305301)],
    ![(254201,255638), (180477,181795), (110853,112060), (43886,45001), (87386,88514), (155913,157142), (228068,229412), (305102,306565)],
    ![(252982,254418), (179334,180652), (109766,110973), (42831,43946), (88453,89581), (157025,158254), (229247,230591), (306365,307829)],
    ![(251762,253199), (178191,179509), (108680,109886), (41777,42892), (89521,90649), (158137,159366), (230427,231770), (307629,309093)],
    ![(250542,251979), (177048,178366), (107593,108800), (40722,41837), (90588,91716), (159249,160478), (231606,232949), (308893,310356)],
    ![(249323,250760), (175905,177223), (106506,107713), (39667,40782), (91656,92784), (160360,161590), (232785,234128), (310157,311620)],
    ![(248103,249540), (174762,176080), (105420,106627), (38612,39727), (92723,93851), (161472,162702), (233964,235308), (311421,312884)],
    ![(246884,248321), (173619,174937), (104333,105540), (37558,38673), (93791,94919), (162584,163814), (235143,236487), (312684,314148)],
    ![(245664,247101), (172476,173794), (103247,104453), (36503,37618), (94858,95986), (163696,164926), (236322,237666), (313948,315411)],
    ![(244445,245882), (171333,172651), (102160,103367), (35448,36563), (95926,97054), (164808,166038), (237501,238845), (315212,316675)],
    ![(243225,244662), (170190,171508), (101073,102280), (34393,35508), (96993,98121), (165920,167150), (238680,240024), (316476,317939)],
    ![(242006,243443), (169047,170365), (99987,101193), (33339,34454), (98061,99189), (167032,168262), (239859,241203), (317739,319203)],
    ![(240786,242223), (167905,169222), (98900,100107), (32284,33399), (99128,100256), (168144,169374), (241038,242382), (319003,320467)]]

def wide : Fin 4 → Fin 11 → ℤ × ℤ := ![
    ![(404509,405305), (320455,321194), (242372,243060), (169366,170012), (100250,100867), (33546,34147), (98407,99023), (167436,168081), (240319,241006), (318250,318988), (402131,402926)],
    ![(403716,404512), (319720,320459), (241688,242375), (168723,169368), (99636,100252), (32946,33547), (99021,99637), (168079,168725), (241003,241690), (318985,319723), (402923,403719)],
    ![(402923,403719), (318985,319724), (241003,241691), (168079,168725), (99021,99638), (32346,32947), (99636,100252), (168723,169368), (241688,242375), (319720,320458), (403716,404511)],
    ![(402131,402927), (318250,318988), (240319,241006), (167436,168082), (98407,99023), (31746,32347), (100250,100866), (169366,170011), (242372,243059), (320455,321193), (404509,405304)]]

def den : ℤ := 32*329462462351828166
def start (j : ℕ) : ℤ := 671000000000000000*j - den

def arcInt (k : Fin 32) (i : Fin 8) := MovingPanels.get (MovingPanels.twelve k).cuts i.val 1
def wideInt (k : Fin 4) (i : Fin 11) := MovingPanels.get (MovingPanels.thirteen k).cuts i.val 1
def arcLambda (k : Fin 32) (i : Fin 8) : ℝ := (arcInt k i:ℝ)/MovingPanels.D
def wideLambda (k : Fin 4) (i : Fin 11) : ℝ := (wideInt k i:ℝ)/MovingPanels.D

theorem wide_checks : ∀ k : Fin 4, ∀ i : Fin 11,
    test phaseB 8 (3*(k.val:ℤ)-6) (3*((k.val:ℤ)+1)-6) (wide k i).1 (wide k i).2 (wideInt k i)
      (Wide13.cuts (Rows.Thirteen.free i)) = true ∧ (wide k i).2 ≤ 410000 := by
  decide +kernel

theorem arc_checks : ∀ k : Fin 32, ∀ i : Fin 8,
    test phaseA den (start k.val) (start (k.val+1)) (arcs k i).1 (arcs k i).2 (arcInt k i)
      (Arc.cuts (Rows.Twelve.free i)) = true ∧ (arcs k i).2 ≤ 330000 := by
  decide +kernel

variable {p : Parameters} {θ : ℝ}

theorem wide_scales (hp : p.σ = 5) (k : Fin 4)
    (hl : phase-0.12 + 0.06*k.val ≤ θ) (hr : θ ≤ phase-0.12 + 0.06*(k.val+1)) (i : Fin 11) :
    let x := Wide13.location (Rows.Thirteen.free i) (Wide13.argument θ)
    |x| ≤ 41 ∧ 0 < wideLambda k i ∧ 0.90*dens p x < (wideLambda k i)^2 ∧
      (wideLambda k i)^2 < 1.12*dens p x := by
  have hk : (k.val:ℝ) ≤ 3 := by exact_mod_cast (show k.val ≤ 3 by omega)
  have hn : (0:ℝ) ≤ k.val := Nat.cast_nonneg _
  have ht : |Wide13.argument θ| ≤ phaseB.value := by
    change |(θ-phase)/0.16| ≤ _
    norm_num [phaseB,Axis.value,abs_le]
    constructor <;> linarith only [hl,hr,hk,hn]
  have hx : ((3*(k.val:ℤ)-6:ℤ):ℝ)/((8:ℤ):ℝ) ≤ Wide13.argument θ := by
    change _ ≤ (θ-phase)/0.16
    push_cast
    norm_num
    linarith only [hl]
  have hy : Wide13.argument θ ≤ ((3*((k.val:ℤ)+1)-6:ℤ):ℝ)/((8:ℤ):ℝ) := by
    change (θ-phase)/0.16 ≤ _
    push_cast
    norm_num
    linarith only [hr]
  obtain ⟨_,hu,h⟩ := sound hp (by decide) (by norm_num [phaseB,Axis.value]) ht
    (by decide) hx hy (wide_checks k i).1
  have hi : ((wide k i).2:ℝ) ≤ 410000 := by exact_mod_cast (wide_checks k i).2
  exact ⟨hu.trans (by linarith only [hi]),h⟩

theorem arc_scales (hp : p.σ = 5) (k : Fin 32)
    (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32) (i : Fin 8) :
    let x := Arc.location (Rows.Twelve.free i) (Arc.argument θ)
    |x| ≤ 33 ∧ 0 < arcLambda k i ∧ 0.90*dens p x < (arcLambda k i)^2 ∧
      (arcLambda k i)^2 < 1.12*dens p x := by
  have hk : (k.val:ℝ) ≤ 31 := by exact_mod_cast (show k.val ≤ 31 by omega)
  have hn : (0:ℝ) ≤ k.val := Nat.cast_nonneg _
  have ht : |Arc.argument θ| ≤ phaseA.value :=
    phase_ellipse (θ:=θ) (by linarith only [hl,hn]) (by linarith only [hr,hk])
  have hx : (start k.val:ℝ)/den ≤ Arc.argument θ := by
    unfold start den Arc.argument
    push_cast
    norm_num
    linarith only [hl]
  have hy : Arc.argument θ ≤ (start (k.val+1):ℝ)/den := by
    unfold start den Arc.argument
    push_cast
    norm_num
    linarith only [hr]
  obtain ⟨_,hu,h⟩ := sound hp (by decide) (by norm_num [phaseA,Axis.value]) ht
    (by decide) hx hy (arc_checks k i).1
  have hi : ((arcs k i).2:ℝ) ≤ 330000 := by exact_mod_cast (arc_checks k i).2
  exact ⟨hu.trans (by linarith only [hi]),h⟩

end Wits.Gaussian.V14.Outer.Debit.Moving.Zone

end
end

-- V14NewGramAbstractScale
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Full
open Parameters Central Rows Rows.Thirteen Local13 MovingPanels
set_option maxHeartbeats 35000000
set_option maxRecDepth 45000
set_option Elab.async false

def baseCut : Fin 11 → ℤ := ![403690,319696,241665,168701,99615,32926,99615,168701,241665,319696,403690]
def factorKey (i : Fin 11) : ℤ := (baseCut i)^2/2500
theorem minCutTests : ∀ i : Fin 11, 0 < baseCut i ∧
    (Outer.lower phaseB 5000 (baseCut i) (minus (cuts (free i)) []) = true ∨
     Outer.lower phaseB 5000 (baseCut i) (minus [] (cuts (free i))) = true) := by
  decide +kernel

theorem scaleTests : ∀ i : Fin 11,
    0 < rawScale i ∧ 2500*factorKey i ≤ (baseCut i)^2 ∧
    995*39895*1000000000000000*MovingPanels.D^2 <
      1000*500000*(rawScale i)^2*Gap.Lift.e (factorKey i) := by
  decide +kernel

variable {p : Parameters} {θ : ℝ}

theorem abs_min_cut (hθ : |θ-phase| ≤ 0.002) (i : Fin 11) :
    (baseCut i:ℝ)/10000 ≤ |refcut θ (free i)| := by
  have he : |argument θ| ≤ (5000:ℕ)/(10000:ℝ) := by
    change |(θ-phase)/0.004| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.004),div_le_iff₀ (by norm_num)]
    norm_num
    linarith only [hθ]
  have hh {C : List ℤ} (h : Outer.lower phaseB 5000 (baseCut i) C = true) :
      (baseCut i:ℝ)/10000 < curve C (argument θ) :=
    lower_curve (by decide) (by norm_num [phaseB,Axis.value])
      (he.trans (by norm_num [phaseB,Axis.value])) he h
  change _ ≤ |curve (cuts (free i)) (argument θ)|
  rcases (minCutTests i).2 with h|h
  · have h₁ := hh h
    rw [curve_minus,show curve [] (argument θ) = 0 from rfl,sub_zero] at h₁
    exact h₁.le.trans (le_abs_self _)
  have h₁ := hh h
  rw [curve_minus,show curve [] (argument θ) = 0 from rfl,zero_sub] at h₁
  exact h₁.le.trans (neg_le_abs _)

theorem scale_lower (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.002) (i : Fin 11) :
    0.995*dens p (refcut θ (free i)) < (lam i)^2 := by
  have h₀ := (Int.cast_lt (R:=ℝ)).mpr (minCutTests i).1
  have h₁ := (Int.cast_le (R:=ℝ)).mpr (scaleTests i).2.1
  have h₂ := (Int.cast_lt (R:=ℝ)).mpr (scaleTests i).2.2
  push_cast at h₀ h₁ h₂
  let x := refcut θ (free i)
  have hu := pow_le_pow_left₀ (by positivity) (abs_min_cut hθ i) 2
  rw [sq_abs] at hu
  have he : (Gap.Lift.e (factorKey i):ℝ)/1000000000000000 ≤ Real.exp (x^2/50) := by
    refine (Gap.Lift.down _).trans (Real.exp_le_exp.mpr ?_)
    unfold x
    linarith only [h₁,hu]
  have hd : 0 < (MovingPanels.D:ℝ) := by norm_num [MovingPanels.D]
  have hl : 0.995*0.39895/5 < (lam i)^2*((Gap.Lift.e (factorKey i):ℝ)/1000000000000000) := by
    rw [lam,div_pow,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
    linarith only [h₂]
  rw [dens_eq hp,neg_div,Real.exp_neg,←div_eq_mul_inv,←mul_div_assoc,div_lt_iff₀ (Real.exp_pos _)]
  exact lt_of_le_of_lt (by linarith only [Gap.Lift.normal_high]) (hl.trans_le
    (mul_le_mul_of_nonneg_left he (sq_nonneg _)))


theorem highTests : ∀ i : Fin 11, 0 ≤ Lift13.floorD i ∧
    50000000*(unitsH:ℤ)*(rawScale i)^2 <
      112*39894*Lift13.floorD i*MovingPanels.D^2 := by decide +kernel

theorem scale_upper (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.003) (i : Fin 11) :
    (lam i)^2 < 1.12*dens p (refcut θ (free i)) := by
  have hf := (Int.cast_le (R:=ℝ)).mpr (highTests i).1
  have he := (Int.cast_lt (R:=ℝ)).mpr (highTests i).2
  push_cast at hf he
  have hh : 0.39894/5 ≤ dens p 0 := by
    rw [dens_eq hp,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,Real.exp_zero,mul_one]
    linarith only [Gap.Lift.normal_low]
  have hd : 0 < (MovingPanels.D:ℝ) := D_positive
  have hu : 0 < (unitsH:ℝ) := units_positive
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (Lift13.priced hp hθ i) (by norm_num))
  unfold massUnit
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hh hu.le) hf) (by norm_num))
  rw [lam,div_pow,div_mul_eq_mul_div,←mul_div_assoc,div_lt_div_iff₀ (by positivity) hu]
  linarith only [he]

theorem full (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.002) (i : Fin 11) :
    0.995*dens p (refcut θ (free i)) < (lam i)^2 ∧
    (lam i)^2 < 1.12*dens p (refcut θ (free i)) :=
  ⟨scale_lower hp hθ i,scale_upper hp (hθ.trans (by norm_num)) i⟩

end Wits.Gaussian.V14.Outer.Debit.Common.Full

end
end

-- V14NewGramAbstractActual
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving
open Central Parameters MovingPanels
set_option maxHeartbeats 11500000
set_option maxRecDepth 20000
set_option Elab.async false
variable {p : Parameters} {n m : ℕ} {s : Bool} {c v l : Fin n → ℝ}
    {η ζ β V θ L : ℝ} {P : Panel} {ρ di dout dw : ℝ}

/-- Cut velocities are indexed only by their free coordinates. -/
def total (p : Parameters) (c v : Fin n → ℝ) :=
  Real.sqrt (∑ i, dens p (c i)*(v i)^2)

def shortSel : Fin 8 → Fin 11 := ![1,2,3,4,6,7,8,9]
def wideCuts (θ : ℝ) (i : Fin 11) := Wide13.location (Rows.Thirteen.free i) (Wide13.argument θ)
/-- Record inclusion is needed only for the three integrals below. All
    source weights, domains, edge velocities and costs are real. -/
def Comparison (p : Parameters) (L : ℝ) (c l : Fin n → ℝ) (sel : Fin n → Fin m)
    (P : Panel) (speed di dout dw d : ℝ) : Prop :=
  ∀ (v : Fin n → ℝ) (C : Fin (m+1) → V13.Flow.Cell)
      (Q : Fin (m+1) → Fin n → ℝ) (η ζ β : ℝ),
    (∀ i, |v i| ≤ speed) → 0 ≤ ζ → 0 ≤ β → Grid C sel c v →
    (C 0).l = -L → (C (Fin.last m)).r = L →
    (∀ i, (C i).q = ∑ j, Q i j * v j) →
    (∀ t ∈ Icc (0:ℝ) 1,
      (∑ i, ∫ x in V13.Flow.left (C i) t..V13.Flow.right (C i) t,
        (∑ j, (Q i j/l j)^2)*dens p x) ≤ raw P + 1e-6) →
    (∀ t ∈ Ioo (0:ℝ) 1, ∀ a ∈ Ioo (0:ℝ) t, form (MovingPanels.lower P) (magnitude l v) ≤
        V13.Flow.gram C (dens p) 0.04 t a) →
    (∀ a ∈ Icc (0:ℝ) 1, V13.Flow.fieldNorm C (dens p) 1
      (V13.Flow.gfield C (dens p) 0.04 a)^2 ≤ form (MovingPanels.upper P) (magnitude l v)) →
    V13.Flow.fieldNorm C (dens p) 0 (V13.Flow.Gfield C (dens p) 0.04 0) ≤ η →
    (∑ j, dens p (c j)*(contrast p C sel j)^2) ≤ ζ^2 →
    (∀ t ∈ Icc (0:ℝ) 1, ∀ i, ∀ x ∈ Icc (V13.Flow.left (C i) t) (V13.Flow.right (C i) t) \
      Icc (V13.Flow.left (C i) 0) (V13.Flow.right (C i) 0),
        |V13.Flow.Gfield C (dens p) 0.04 0 i x| ≤ β) →
    (∀ t ∈ Icc (0:ℝ) 1, V13.Flow.fieldNorm C (dens p) t (V13.Flow.fieldQ C) ≤ 2.8*total p c v) ∧
    ∀ T : ℝ → ℝ, Measurable T →
      (∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc (-L) L, |T x| ≤ K) →
      Curved p L (signal C (edges C) 1) T →
      let W := norm p L (signal C (edges C) 1) T
      let V := total p c v
      let A := Real.sqrt (η^2 + 2.3*β^2*V)
      fittedJ (mu p L) 0.04 (signal C (edges C) 0) + di*contribution p c v false ^ 2 +
        dout*contribution p c v true ^ 2 + dw*W^2 - 5.6*A*V - 2*A*W - d*ζ*V ≤
        fittedJ (mu p L) 0.04 T

private theorem compare (hp : p.σ = 5) (hL : 0 < L)
    (e : Entry n s P ρ di dout dw) (sel : Fin n → Fin m) (hn : n ≤ 11)
    (hr : ∀ i, |c i| ≤ if s then 33 else 41)
    (hl : ∀ i, 0 < l i) (hs : ∀ i, ρ*dens p (c i) ≤ l i^2)
    (hu : ∀ i, l i^2 < 1.12*dens p (c i)) :
    Comparison p L c l sel P (if s then 0.415 else 0.45) di dout dw (dc s) := by
  intro v C Q η ζ β hv hz hb r h₀ h₁ hq hf hm hg he hj hi
  have b := partition r h₀ h₁
  have R := canonical_rows hp hL r h₀ h₁
  have hs' : (∑ i, dens p (c i)*(v i)^2) = total p c v ^ 2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun i _ =>
      mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _))).symm
  have H : Enclosure p L P v l C (values p C (edges C)) := by
    refine ⟨?_,hm,hg⟩
    intro t ht
    refine ⟨normalized (edges C) Q l t,columns p L (edges C) Q l t,
      .of_forall (column_identity r b ht Q l hl hq),?_⟩
    rw [columns_integral r b ht]
    exact hf t ht
  have I : Initial p L c v C sel (values p C (edges C)) η ζ β := by
    refine initial hp hL r b hb he hj ?_
    intro t ht i
    rw [b.left,b.right,b.left,b.right]
    exact hi t ht i
  obtain ⟨lift,cost⟩ := reduction hp hL e ⟨hn,hr,hv⟩ (fun i => (hl i).le) hs
    (fun i => (hu i).le) (Real.sqrt_nonneg _) hs' hz r R H I
  refine ⟨lift,?_⟩
  intro T hT ht hc
  have h := cost T hT ht hc
  unfold target at h
  rw [agrees hL r b (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) p] at h
  exact h

theorem all_twelve (hp : p.σ = 5) (k : Fin 32)
    (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32) :
    Comparison p 44 (shortCuts θ) (Zone.arcLambda k) shortSel (MovingPanels.twelve k)
      0.415 0.020 0.063 0.008 1.35 := by
  have h := Zone.arc_scales hp k hl hr
  exact compare hp (by norm_num) (Entry.twelve k) shortSel (by decide)
    (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2.1.le) (fun i => (h i).2.2.2)

theorem all_wide (hp : p.σ = 5) (k : Fin 4)
    (hl : phase-0.12 + 0.06*k.val ≤ θ) (hr : θ ≤ phase-0.12 + 0.06*(k.val+1)) :
    Comparison p 49.4 (wideCuts θ) (Zone.wideLambda k) longSel (MovingPanels.thirteen k)
      0.45 0.020 0.063 0.008 1.50 := by
  have h := Zone.wide_scales hp k hl hr
  exact compare hp (by norm_num) (Entry.wide k) longSel (by decide)
    (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2.1.le) (fun i => (h i).2.2.2)

theorem all_local (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.002) :
    Comparison p 49.4 (localCuts θ) Common.lam longSel panel_local_0
      0.45 0.020 0.063 0.008 1.50 ∧
    Comparison p 49.4 (localCuts θ) Common.lam longSel panel_local_0
      0.45 0.060 0.085 0.020 1.50 := by
  have h := Common.Full.full hp hθ
  have hr (i : Fin 11) : |localCuts θ i| ≤ 41 := by
    have hi : ∀ j : Fin 11, Lift13.span j ≤ 41000 := by decide +kernel
    have h' : (Lift13.span i:ℝ) ≤ 41000 := by exact_mod_cast hi i
    exact (Lift13.interval (hθ.trans (by norm_num)) i).trans (by linarith only [h'])
  have hlo (i : Fin 11) : 0.90 * dens p (localCuts θ i) ≤ Common.lam i ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (0.90:ℝ) ≤ 0.995)
      (show 0 ≤ dens p (localCuts θ i) from gaussianPDFReal_nonneg ..)) (h i).1.le
  exact ⟨compare hp (by norm_num) Entry.central longSel (by decide) hr Common.lam_pos
    hlo (fun i => (h i).2),compare hp (by norm_num) Entry.strong longSel (by decide) hr
      Common.lam_pos (fun i => (h i).1.le) (fun i => (h i).2)⟩


private theorem slot (n : ℕ) (hn : 0 < n) (w x : ℝ) (hx : 0 ≤ x) (hu : x ≤ n*w) :
    ∃ k : Fin n, k.val*w ≤ x ∧ x ≤ (k.val+1)*w := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n*w ≤ x
    · refine ⟨Fin.last n,h,?_⟩
      simpa only [Fin.val_last,Nat.cast_add,Nat.cast_one] using hu
    · have hn' : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp [hx] at h)
      obtain ⟨k,hl,hr⟩ := ih hn' (le_of_not_ge h)
      exact ⟨k.castSucc,hl,hr⟩

theorem cover_twelve (hp : p.σ = 5) (hl : 0 ≤ θ) (hr : θ ≤ phase + 0.060) :
    ∃ k : Fin 32, 3.355*k.val/32 ≤ θ ∧ θ ≤ 3.355*(k.val+1)/32 ∧
      Comparison p 44 (shortCuts θ) (Zone.arcLambda k) shortSel (MovingPanels.twelve k)
        0.415 0.020 0.063 0.008 1.35 := by
  obtain ⟨k,ha,hb⟩ := slot 32 (by decide) (3.355/32) θ hl
    (by unfold phase at hr; norm_num; linarith only [hr])
  have a : 3.355*k.val/32 ≤ θ := by linarith only [ha]
  have b : θ ≤ 3.355*(k.val+1)/32 := by linarith only [hb]
  exact ⟨k,a,b,all_twelve hp k a b⟩

theorem cover_wide (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.12) :
    ∃ k : Fin 4, phase-0.12+0.06*k.val ≤ θ ∧ θ ≤ phase-0.12+0.06*(k.val+1) ∧
      Comparison p 49.4 (wideCuts θ) (Zone.wideLambda k) longSel (MovingPanels.thirteen k)
        0.45 0.020 0.063 0.008 1.50 := by
  obtain ⟨k,ha,hb⟩ := slot 4 (by decide) 0.06 (θ-phase+0.12)
    (by linarith only [(abs_le.mp hθ).1]) (by norm_num; linarith only [(abs_le.mp hθ).2])
  have a : phase-0.12+0.06*k.val ≤ θ := by linarith only [ha]
  have b : θ ≤ phase-0.12+0.06*(k.val+1) := by linarith only [hb]
  exact ⟨k,a,b,all_wide hp k a b⟩

end Wits.Gaussian.V14.Outer.Debit.Moving

end
end

-- V14NewGramAbstractGrid
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Trial
open Central Parameters
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option Elab.async false
variable {n m : ℕ} {sel : Fin n → Fin m} {v : Fin n → ℝ}
    {a : Fin (m+2) → ℝ} {θ : ℝ}

def idx (sel : Fin n → Fin m) (j : Fin n) := (sel j).succ.castSucc
def speed (sel : Fin n → Fin m) (v : Fin n → ℝ) (k : Fin (m+2)) : ℝ :=
  if h : ∃ j, idx sel j = k then v (Classical.choose h) else 0

theorem at_free (h : Function.Injective sel) (v : Fin n → ℝ) (i : Fin n) :
    speed sel v (idx sel i) = v i := by
  have ex : ∃ j, idx sel j = idx sel i := ⟨i,rfl⟩
  rw [speed,dif_pos ex]
  apply congrArg v
  apply h
  exact Fin.ext (Nat.succ.inj (congrArg Fin.val (Classical.choose_spec ex)))

theorem at_pin (j : Fin m) (hj : ∀ i, sel i ≠ j) :
    speed sel v j.succ.castSucc = 0 := by
  rw [speed,dif_neg]
  rintro ⟨i,h⟩
  exact hj i (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))

theorem at_start : speed sel v 0 = 0 := by
  rw [speed,dif_neg]
  rintro ⟨i,h⟩
  have he : (sel i).val+1 = 0 := congrArg Fin.val h
  omega

theorem at_end : speed sel v (Fin.last m).succ = 0 := by
  rw [speed,dif_neg]
  rintro ⟨i,h⟩
  have he : (sel i).val+1 = m+1 := congrArg Fin.val h
  omega

theorem travel (sel : Fin n → Fin m) (hv : ∀ i, |v i| ≤ 0.45)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (k : Fin (m+2)) :
    |t*speed sel v k| ≤ 0.45 := by
  rw [abs_mul,abs_of_nonneg ht.1]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) ht.2)
  rw [speed]
  split
  · exact hv _
  · norm_num

def u (a : Fin (m+2) → ℝ) (P : Fin (m+1) → Outer.Polynomial) (t : ℝ)
    (i : Fin (m+1)) (x : ℝ) :=
  Outer.trial (P i) t (2*(x-a i.castSucc)/(a i.succ-a i.castSucc)-1)

theorem smooth (a : Fin (m+2) → ℝ) (P : Fin (m+1) → Outer.Polynomial) (t : ℝ)
    (i : Fin (m+1)) : ContDiff ℝ 1 (u a P t i) := by
  exact (Common.Shell.smooth_trial (P i) t).comp
    (show ContDiff ℝ 1 (fun x : ℝ => 2*(x-a i.castSucc)/(a i.succ-a i.castSucc)-1) by
      simp only [div_eq_mul_inv]
      exact ((contDiff_const.mul (contDiff_id.sub contDiff_const)).mul contDiff_const).sub contDiff_const)

def state (a : Fin (m+2) → ℝ) (P : Fin (m+1) → Outer.Polynomial) (t : ℝ)
    (sel : Fin n → Fin m) (v : Fin n → ℝ) (q : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    V13.Flow.Cell where
  l := a i.castSucc
  r := a i.succ
  vl := speed sel v i.castSucc
  vr := speed sel v i.succ
  u := u a P t i
  hu := (smooth a P t i).continuous
  q := q i

theorem grid (hs : Function.Injective sel) (hv : ∀ i, |v i| ≤ 0.45)
    (ha : ∀ i : Fin (m+1), 1 < a i.succ-a i.castSucc)
    (P : Fin (m+1) → Outer.Polynomial) (t : ℝ) (q : Fin (m+1) → ℝ) :
    Grid (state a P t sel v q) sel (fun j => a (idx sel j)) v := by
  refine ⟨⟨at_start,at_end,fun _ => rfl,fun _ => rfl⟩,?_,smooth a P t,hs,
    fun j h => at_pin j h,fun _ => rfl,at_free hs v⟩
  intro b hb i
  change a i.castSucc + b*speed sel v i.castSucc < a i.succ + b*speed sel v i.succ
  linarith only [ha i,(abs_le.mp (travel sel hv hb i.castSucc)).2,
    (abs_le.mp (travel sel hv hb i.succ)).1]

end Wits.Gaussian.V14.Outer.Debit.Moving.Trial

end
end

-- V14NewGramAbstractLift
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Zone
open MovingPanels
set_option maxHeartbeats 115000000
set_option maxRecDepth 48000
set_option Elab.async false

theorem twelve_register : ∀ k : Fin 32, ∀ i : Fin 12, ∀ j : Fin 8,
    component (MovingPanels.twelve k) i.val j.val * 2^87 =
      Rows.Twelve.matrix k i j * MovingPanels.D := by decide +kernel

theorem wide_register : ∀ k : Fin 4, ∀ i : Fin 13, ∀ j : Fin 11,
    component (MovingPanels.thirteen k) i.val j.val * 2^105 =
      Lift.matrix i j * MovingPanels.D := by decide +kernel

theorem twelve_shift (k : Fin 32) (i : Fin 12) (v : Fin 8 → ℝ) :
    Rows.Twelve.translate k i v = ∑ j, qentry (MovingPanels.twelve k) i j * v j := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [extraction _ _ _ (twelve_register k i j),div_mul_eq_mul_div]

theorem wide_shift (k : Fin 4) (i : Fin 13) (v : Fin 11 → ℝ) :
    Lift.shift v i = ∑ j, qentry (MovingPanels.thirteen k) i j * v j := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [extraction _ _ _ (wide_register k i j),div_mul_eq_mul_div]

end Wits.Gaussian.V14.Outer.Debit.Moving.Zone

end
end

-- V14NewGramAbstractGeometry
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Trial
open Central Parameters
set_option maxHeartbeats 15500000
set_option maxRecDepth 28000
set_option Elab.async false
variable {θ : ℝ}

def wide (θ : ℝ) := fun i => Wide13.location i (Wide13.argument θ)

def shortTrial (k : Fin 32) (θ : ℝ) (v : Fin 8 → ℝ) :=
  state (short θ) Arc.cells (Arc.argument θ) shortSel v
    (fun i => Rows.Twelve.translate k i v)
def wideTrial (θ : ℝ) (v : Fin 11 → ℝ) :=
  state (wide θ) Wide13.cells (Wide13.argument θ) longSel v (Lift.shift v)
def localTrial (θ : ℝ) (v : Fin 11 → ℝ) :=
  state (refcut θ) Local13.cells (Local13.argument θ) longSel v (Lift.shift v)

theorem wide_ends (θ : ℝ) : wide θ 0 = -49.4 ∧ wide θ 13 = 49.4 := by
  change evaluate (Wide13.argument θ) ordinate 0 ((-39520000000000000000000:ℤ)::List.replicate 20 0) = -49.4 ∧
    evaluate (Wide13.argument θ) ordinate 0 ((39520000000000000000000:ℤ)::List.replicate 20 0) = 49.4
  constructor <;> rw [evaluate,zero_tail,cheb] <;> norm_num [ordinate,scale]

theorem short_width (hl : 0 ≤ θ) (hr : θ ≤ 3.355) (i : Fin 12) :
    1 < short θ i.succ - short θ i.castSucc := by
  have haux : ∀ i : Fin 12, Outer.lower phaseA 10454 10000
      (minus (Arc.cuts i.succ) (Arc.cuts i.castSucc)) = true := by decide +kernel
  have ht : |Arc.argument θ| ≤ phaseA.value := phase_ellipse hl (by linarith only [hr])
  refine lt_of_eq_of_lt ?_ (lower12 ht (haux i))
  norm_num

theorem short_grid (hl : 0 ≤ θ) (hr : θ ≤ 3.355) (k : Fin 32)
    {v : Fin 8 → ℝ} (hv : ∀ i, |v i| ≤ 0.415) :
    Grid (shortTrial k θ v) shortSel (shortCuts θ) v := by
  have hs : Function.Injective shortSel := by
    have h : ∀ i j, shortSel i = shortSel j → i = j := by decide +kernel
    exact fun i j => h i j
  have e : shortCuts θ = fun i => short θ (idx shortSel i) := by
    have h : ∀ i, Rows.Twelve.free i = idx shortSel i := by decide +kernel
    funext i
    exact congrArg (short θ) (h i)
  rw [e]
  exact grid hs (fun i => (hv i).trans (by norm_num)) (short_width hl hr) _ _ _

theorem long_inj : Function.Injective longSel := by
  have h : ∀ i j, longSel i = longSel j → i = j := by decide +kernel
  exact fun i j => h i j

theorem long_indices : ∀ i, Rows.Thirteen.free i = idx longSel i := by decide +kernel

theorem wide_grid (hθ : |θ-phase| ≤ 0.12) {v : Fin 11 → ℝ} (hv : ∀ i, |v i| ≤ 0.45) :
    Grid (wideTrial θ v) longSel (wideCuts θ) v := by
  have ht : |Wide13.argument θ| ≤ 0.75 := by
    change |(θ-phase)/0.16| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.16),div_le_iff₀ (by norm_num)]
    linarith only [hθ]
  have e : wideCuts θ = fun i => wide θ (idx longSel i) := by
    funext i
    exact congrArg (wide θ) (long_indices i)
  rw [e]
  have ha (i : Fin 13) : 1 < wide θ i.succ - wide θ i.castSucc :=
    lt_trans (by norm_num) (Wide13.nominal_width ht i)
  exact grid long_inj hv ha _ _ _

theorem local_grid (hθ : |θ-phase| ≤ 0.002) {v : Fin 11 → ℝ} (hv : ∀ i, |v i| ≤ 0.45) :
    Grid (localTrial θ v) longSel (localCuts θ) v := by
  have ht := small_argument (hθ.trans (by norm_num))
  have e : localCuts θ = fun i => refcut θ (idx longSel i) := by
    funext i
    exact congrArg (refcut θ) (long_indices i)
  rw [e]
  have ha (i : Fin 13) : 1 < refcut θ i.succ - refcut θ i.castSucc :=
    lt_trans (by norm_num) (Local13.nominal_width ht i)
  exact grid long_inj hv ha _ _ _

end Wits.Gaussian.V14.Outer.Debit.Moving.Trial

end
end

-- V14NewGramAbstractQuote
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving
open Central Parameters MovingPanels Zone Trial
set_option maxHeartbeats 14000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {p : Parameters} {n m : ℕ} {s : Bool} {c v l : Fin n → ℝ}
    {θ L : ℝ} {P : Panel} {ρ di dout dw d speed : ℝ}
    {C : Fin (m+1) → V13.Flow.Cell} {sel : Fin n → Fin m}

def Allowance (p : Parameters) (P : Panel) (l : Fin n → ℝ)
    (C : Fin (m+1) → V13.Flow.Cell) :=
  ∀ t ∈ Icc (0:ℝ) 1,
    (∑ i, ∫ x in V13.Flow.left (C i) t..V13.Flow.right (C i) t,
      (∑ j : Fin n, (qentry P i j/l j)^2)*dens p x) ≤ raw P

def Controls (p : Parameters) (c v : Fin n → ℝ) (C : Fin (m+1) → V13.Flow.Cell) :=
  ∀ t ∈ Icc (0:ℝ) 1, V13.Flow.fieldNorm C (dens p) t (V13.Flow.fieldQ C) ≤
    2.8*total p c v

theorem controls (hp : p.σ = 5) (hL : 0 < L)
    (e : Entry n s P ρ di dout dw) (r : Grid C sel c v)
    (h₀ : (C 0).l = -L) (h₁ : (C (Fin.last m)).r = L)
    (hl : ∀ j, 0 < l j) (hu : ∀ i, l i^2 < 1.12*dens p (c i))
    (hq : ∀ i, (C i).q = ∑ j, qentry P i j * v j) (h : Allowance p P l C) :
    Controls p c v C := by
  intro t ht
  have R := canonical_rows hp hL r h₀ h₁
  have b := partition r h₀ h₁
  have hv : (∑ i, dens p (c i)*(v i)^2) = total p c v ^ 2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun i _ =>
      mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _))).symm
  rw [R.lifted t ht]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _),
    lift_bound e (fun i => (hu i).le) hv (R.velocity t ht)
      (normalized (edges C) (qentry P) l t) (columns _ _ _ _ _ _)
      (.of_forall (column_identity r b ht (qentry P) l hl hq)) ?_⟩
  rw [columns_integral r b ht]
  exact (h t ht).trans (le_add_of_nonneg_right (by norm_num))

/-- The remaining analytic inclusions in the moving comparison.
    Both concern the differentiated rows, at their indicated times. -/
def Forms (p : Parameters) (P : Panel) (l v : Fin n → ℝ) (C : Fin (m+1) → V13.Flow.Cell) :=
  (∀ t ∈ Ioo (0:ℝ) 1, ∀ a ∈ Ioo (0:ℝ) t,
    form (MovingPanels.lower P) (magnitude l v) ≤ V13.Flow.gram C (dens p) 0.04 t a) ∧
  (∀ a ∈ Icc (0:ℝ) 1, V13.Flow.fieldNorm C (dens p) 1
    (V13.Flow.gfield C (dens p) 0.04 a)^2 ≤ form (MovingPanels.upper P) (magnitude l v))

def Price (p : Parameters) (L : ℝ) (c v : Fin n → ℝ) (sel : Fin n → Fin m)
    (C : Fin (m+1) → V13.Flow.Cell) (di dout dw d : ℝ) :=
  ∀ η ζ β : ℝ, 0 ≤ ζ → 0 ≤ β →
    V13.Flow.fieldNorm C (dens p) 0 (V13.Flow.Gfield C (dens p) 0.04 0) ≤ η →
    (∑ j, dens p (c j)*(contrast p C sel j)^2) ≤ ζ^2 →
    (∀ t ∈ Icc (0:ℝ) 1, ∀ i, ∀ x ∈ Icc (V13.Flow.left (C i) t) (V13.Flow.right (C i) t) \
      Icc (V13.Flow.left (C i) 0) (V13.Flow.right (C i) 0),
        |V13.Flow.Gfield C (dens p) 0.04 0 i x| ≤ β) →
    ∀ T : ℝ → ℝ, Measurable T →
      (∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc (-L) L, |T x| ≤ K) →
      Curved p L (signal C (edges C) 1) T →
      let W := norm p L (signal C (edges C) 1) T
      let V := total p c v
      let A := Real.sqrt (η^2 + 2.3*β^2*V)
      fittedJ (mu p L) 0.04 (signal C (edges C) 0) + di*contribution p c v false ^ 2 +
        dout*contribution p c v true ^ 2 + dw*W^2 - 5.6*A*V - 2*A*W - d*ζ*V ≤
        fittedJ (mu p L) 0.04 T

theorem settle (e : Comparison p L c l sel P speed di dout dw d)
    (hv : ∀ i, |v i| ≤ speed) (r : Grid C sel c v)
    (h₀ : (C 0).l = -L) (h₁ : (C (Fin.last m)).r = L)
    (hq : ∀ i, (C i).q = ∑ j, qentry P i j * v j)
    (h : Allowance p P l C) (f : Forms p P l v C) :
    Price p L c v sel C di dout dw d := by
  intro η ζ β hz hb he hj hi
  exact (e v C (qentry P) η ζ β hv hz hb r h₀ h₁ hq
    (fun t ht => (h t ht).trans (le_add_of_nonneg_right (by norm_num))) f.1 f.2 he hj hi).2

end Wits.Gaussian.V14.Outer.Debit.Moving

end
end
