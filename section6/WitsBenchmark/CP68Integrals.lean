/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP68Frame

@[expose] public section

-- V14NewGramAbstractAverage
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V11 V13.FixedPath Phase.Ellipse.Motion
set_option maxRecDepth 21000
set_option maxHeartbeats 12500000
set_option Elab.async false
variable {l r : ℝ} {f g : ℝ → ℝ} {K : ℝ → ℂ}

def average (l r : ℝ) (disc : Bool) (f : ℝ → ℝ) :=
  if disc then ∑ k, ruleCoeff k*(span l r*f (mapped l r (ruleNode k)))
  else ∫ x in l..r, f x

def cumulative (l r : ℝ) (disc : Bool) (K : ℝ → ℂ) :=
  if disc then ∑ k, (ruleCoeff k:ℂ)*((span l r:ℂ)*K (mapped l r (ruleNode k)))
  else ∫ x in l..r, K x

theorem mono (hl : l < r) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Icc l r, f x ≤ g x) (disc : Bool) :
    average l r disc f ≤ average l r disc g := by
  cases disc
  · exact intervalIntegral.integral_mono_on hl.le (hf.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _) h
  have he : 0 < span l r := half_pos (sub_pos.mpr hl)
  unfold average
  simp only [if_true]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h _ (node_inside hl k)) he.le)
    (le_trans (by norm_num) (nodes k).1.le)

theorem affine (l r : ℝ) (disc : Bool) (hf : Continuous f) (hg : Continuous g) (A B U : ℝ) :
    average l r disc (fun x => A*f x+B*g x-U) =
      A*average l r disc f+B*average l r disc g-U*average l r disc (fun _ => 1) := by
  cases disc
  · change (∫ x in l..r, A*f x+B*g x-U) =
      A*(∫ x in l..r, f x)+B*(∫ x in l..r, g x)-U*(∫ _ in l..r, (1:ℝ))
    have h₁ : Continuous (fun x => A*f x) := continuous_const.mul hf
    have h₂ : Continuous (fun x => B*g x) := continuous_const.mul hg
    erw [intervalIntegral.integral_sub ((h₁.add h₂).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
    ring
  simp only [average,if_true,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem unit_mass (hl : l < r) (hu : r-l < 13.1) (disc : Bool) :
    average l r disc (fun _ => 1) ≤ 15 := by
  cases disc
  · simp only [average,Bool.false_eq_true,if_false,intervalIntegral.integral_const,
      smul_eq_mul,mul_one]
    exact hu.le.trans (by norm_num)
  simp only [average,if_true,mul_one,←Finset.sum_mul]
  have ht : 0 < span l r := half_pos (sub_pos.mpr hl)
  have hs : (∑ k, ruleCoeff k) ≤ 2.001 :=
    (Finset.sum_le_sum fun k _ => le_abs_self (ruleCoeff k)).trans Phase.Ellipse.Motion.weights
  exact (mul_le_mul hs (show span l r ≤ 6.55 by unfold span;linarith only [hu])
    ht.le (by norm_num)).trans (by norm_num)

theorem projection (hl : l < r) (h : Continuous K) (w : ℂ) (disc : Bool) :
    average l r disc (fun x => (w*K x).re) = (w*cumulative l r disc K).re := by
  cases disc
  · change (∫ x in l..r, (w*K x).re) = (w*∫ x in l..r, K x).re
    rw [←intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hl.le,
      intervalIntegral.integral_of_le hl.le]
    exact integral_re ((continuous_const.mul h).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  simp only [average,cumulative,if_true,Finset.mul_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm w,mul_left_comm w]
  simp only [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero]

theorem triangle (hl : l < r) (_h : Continuous K) (disc : Bool) :
    ‖cumulative l r disc K‖ ≤ average l r disc (fun x => ‖K x‖) := by
  cases disc
  · change ‖∫ x in l..r, K x‖ ≤ ∫ x in l..r, ‖K x‖
    rw [intervalIntegral.integral_of_le hl.le,intervalIntegral.integral_of_le hl.le]
    exact norm_integral_le_integral_norm _
  simp only [average,cumulative,if_true]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro k _
  have he : 0 < span l r := half_pos (sub_pos.mpr hl)
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos he,abs_of_pos (lt_trans (by norm_num) (nodes k).1)]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractModulus
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V11 V13.FixedPath
set_option maxRecDepth 26000
set_option maxHeartbeats 12500000
set_option Elab.async false
variable {m : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a : ℝ} {z : ℂ}

def Kcell (p : Parameters) (c : Cell) (a r : ℝ) (z : ℂ) (disc : Bool) :=
  cumulative (left c a) (right c a) disc (kernel p c a r z)
def den (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (z : ℂ) (disc : Bool) :=
  ∑ i, Kcell p (C i) a r z disc
def keep (z : ℂ) := inflate z*0.23
def bonus (z : ℂ) := inflate z*adjust z.re*0.009
def loss (z : ℂ) := inflate z*adjust z.re*(2*Real.exp (-128))

theorem Frame.step (h : Frame p C r a) (hz : |z.im| ≤ 0.083)
    (i : Fin (m+1)) (disc : Bool) :
    keep z*part p (C i) a r z.re disc + bonus z*part p (C i) a r (anchor z.re) disc -
      loss z*15 ≤ (turn z*Kcell p (C i) a r z disc).re := by
  let c := C i
  let l := left c a
  let b := right c a
  have hf := atom_cont h.sigma c a r z.re
  have hg := atom_cont h.sigma c a r (anchor z.re)
  have hu : 0 < loss z := by unfold loss inflate adjust;positivity
  have hw := unit_mass (h.ordered i) (h.envelope.width.moved h.time i).2 disc
  refine (sub_le_sub_left (mul_le_mul_of_nonneg_left hw hu.le) _).trans ?_
  change keep z*average l b disc (atom p c a r z.re) +
    bonus z*average l b disc (atom p c a r (anchor z.re)) -
    loss z*average l b disc (fun _ => 1) ≤ (turn z*cumulative l b disc (kernel p c a r z)).re
  rw [←affine l b disc hf hg,←Translate.projection (h.ordered i) (kernel_cont h.sigma c a r z)]
  refine mono (h.ordered i)
    (((continuous_const.fun_mul hf).fun_add (continuous_const.fun_mul hg)).fun_sub continuous_const)
    (Complex.continuous_re.comp (continuous_const.fun_mul (kernel_cont h.sigma c a r z))) ?_ disc
  intro x hx
  exact le_trans (le_of_eq (by unfold keep bonus loss c;ring)) (h.projection hz hx)

theorem Frame.surplus (h : Frame p C r a) (hm : m ≤ 12) (z : ℂ) (disc : Bool) :
    (∑ _i : Fin (m+1), loss z*15) < bonus z * evidence p C a r (anchor z.re) disc := by
  have hh : ((m+1:ℕ):ℝ) ≤ 13 := by exact_mod_cast (by omega : m+1 ≤ 13)
  have he := exp_lower_nat 22
  norm_num at he
  have hm' : 390*Real.exp (-128) < 0.009*evidence p C a r (anchor z.re) disc := by
    have hb := h.inner (anchor_bounded z.re) disc
    rw [show (-106:ℝ) = 22+(-128) by norm_num,Real.exp_add] at hb
    linarith only [hb,mul_le_mul_of_nonneg_right he (Real.exp_pos (-128)).le,Real.exp_pos (-128)]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hp : 0 < inflate z*adjust z.re := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  unfold loss bonus
  linarith only [mul_lt_mul_of_pos_left hm' hp,
    mul_le_mul_of_nonneg_right hh (mul_pos hp (Real.exp_pos (-128))).le]

theorem Frame.modulus (h : Frame p C r a) (hm : m ≤ 12) (hz : |z.im| ≤ 0.083)
    (disc : Bool) :
    0.23*(inflate z * evidence p C a r z.re disc) < ‖den p C a r z disc‖ := by
  have hi := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h.step hz i disc)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    ←Finset.mul_sum,←Complex.re_sum] at hi
  have hu := h.surplus hm z disc
  have hs : keep z*evidence p C a r z.re disc < (turn z * den p C a r z disc).re := by
    rw [den,Finset.mul_sum]
    unfold evidence at hu ⊢
    apply lt_of_lt_of_le _ hi
    linarith only [hu]
  have hn := hs.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  rw [norm_mul,turn_norm,one_mul,keep] at hn
  exact lt_of_eq_of_lt (by ring) hn

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractReceiver
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V11 V13.FixedPath
set_option maxRecDepth 26000
set_option maxHeartbeats 12500000
set_option Elab.async false
variable {m : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a B : ℝ} {z : ℂ}
    {i : Fin (m+1)} {U : ℝ → ℂ}

def moment (p : Parameters) (c : Cell) (a r : ℝ) (z : ℂ) (disc : Bool)
    (U : ℝ → ℂ) := cumulative (left c a) (right c a) disc
      (fun x => U x * kernel p c a r z x)

def first (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (z : ℂ) (disc : Bool) :=
  ∑ i, moment p (C i) a r z disc (fun x => (RealCell (C i) r a x:ℂ))

def mean (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (z : ℂ) (disc : Bool) :=
  first p C a r z disc / den p C a r z disc

theorem scalar (l b : ℝ) (disc : Bool) (k : ℝ) (f : ℝ → ℝ) :
    average l b disc (fun x => k*f x) = k*average l b disc f := by
  cases disc
  · exact intervalIntegral.integral_const_mul _ _
  simp only [average,if_true,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Frame.bound (h : Frame p C r a) (z : ℂ) (disc : Bool) (hU : Continuous U)
    (hu : ∀ x ∈ Icc (left (C i) a) (right (C i) a), ‖U x‖ ≤ B) :
    ‖moment p (C i) a r z disc U‖ ≤ B*(inflate z * part p (C i) a r z.re disc) := by
  have hf := kernel_cont h.sigma (C i) a r z
  have hg := atom_cont h.sigma (C i) a r z.re
  refine (triangle (h.ordered i) (hU.fun_mul hf) disc).trans ?_
  change _ ≤ B*(inflate z * average (left (C i) a) (right (C i) a) disc (atom p (C i) a r z.re))
  rw [←scalar,←scalar]
  refine mono (h.ordered i) (hU.fun_mul hf).norm
    (continuous_const.fun_mul (continuous_const.fun_mul hg)) ?_ disc
  intro x hx
  rw [norm_mul,←kernel_norm]
  exact mul_le_mul_of_nonneg_right (hu x hx) (norm_nonneg _)

theorem Frame.abs_sum (_h : Frame p C r a) (z : ℂ) (disc : Bool) :
    (∑ i, average (left (C i) a) (right (C i) a) disc
      (fun x => ‖kernel p (C i) a r z x‖)) = inflate z * evidence p C a r z.re disc := by
  rw [evidence,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [kernel_norm,scalar]
  rfl

theorem Frame.real_nonneg (h : Frame p C r a) (y : ℝ) (disc : Bool) :
    0 ≤ evidence p C a r y disc := by
  refine le_trans ?_ (h.single 0 y disc)
  cases disc
  · exact h.envelope.positive h.sigma h.time 0 (y+r)
  exact le_trans (mul_nonneg (by norm_num) (atom_pos ..).le) (h.taken 0 0 y)

theorem Frame.den_positive (h : Frame p C r a) (hm : m ≤ 12) (hz : |z.im| ≤ 0.083)
    (disc : Bool) : 0 < ‖den p C a r z disc‖ :=
  lt_of_le_of_lt (mul_nonneg (by norm_num)
    (mul_nonneg (Real.exp_pos _).le (h.real_nonneg z.re disc))) (h.modulus hm hz disc)

theorem Frame.mean_bound (h : Frame p C r a) (hm : m ≤ 12) (hz : |z.im| ≤ 0.083)
    (disc : Bool) : ‖mean p C a r z disc‖ < 198 := by
  have hn : ‖first p C a r z disc‖ ≤ 45.4*(inflate z*evidence p C a r z.re disc) := by
    rw [evidence,Finset.mul_sum,Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    apply h.bound
    · have := (C i).hu
      unfold RealCell val
      fun_prop
    intro x hx
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (h.bounds.support i a h.time x hx a h.time).1.le
  rw [mean,norm_div,div_lt_iff₀ (h.den_positive hm hz disc)]
  linarith only [hn,h.modulus hm hz disc,h.den_positive hm hz disc]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractEntire
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V11 V13.FixedPath
set_option maxRecDepth 26000
set_option maxHeartbeats 14500000
set_option Elab.async false
variable {m : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a l b : ℝ} {z : ℂ}
    {i : Fin (m+1)} {U : ℝ → ℂ}

theorem since_compact (hl : l < b) {F G : ℂ → ℝ → ℂ}
    (hf : ∀ z, Continuous (F z)) (hg : Continuous (Function.uncurry G))
    (hd : ∀ x z, HasDerivAt (fun w => F w x) (G z x) z) (disc : Bool) :
    Differentiable ℂ (fun z => cumulative l b disc (F z)) := by
  cases disc
  · intro z
    have hm : IsCompact (Metric.closedBall z 1 ×ˢ Icc l b) :=
      (isCompact_closedBall _ _).prod isCompact_Icc
    obtain ⟨M,hM⟩ := hm.exists_bound_of_continuousOn hg.continuousOn
    have hc : AEStronglyMeasurable (G z) (volume.restrict (Ioc l b)) :=
      (hg.comp (continuous_const (y:=z) |>.prodMk continuous_id)).aestronglyMeasurable
    have he : ∀ᵐ x ∂volume.restrict (Ioc l b), ∀ w ∈ Metric.ball z 1, ‖G w x‖ ≤ M := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact fun w hw => hM (w,x) ⟨Metric.ball_subset_closedBall hw,⟨hx.1.le,hx.2⟩⟩
    change DifferentiableAt ℂ (fun w => ∫ x in l..b, F w x) z
    simp only [intervalIntegral.integral_of_le hl.le]
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict (Ioc l b))
      (F:=F) (F':=G) (x₀:=z) (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1))
      (Eventually.of_forall fun w => (hf w).aestronglyMeasurable)
      ((hf z).integrableOn_Icc.mono_set Ioc_subset_Icc_self) hc he
      ((continuous_const (y:=M)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_of_all _ fun x w _ => hd x w)).2.differentiableAt
  unfold cumulative
  simp only [if_true]
  apply Differentiable.fun_sum
  intro k _
  exact differentiable_const _ |>.mul ((differentiable_const _).mul (fun z => (hd _ z).differentiableAt))

theorem weighted (_hp : p.σ = 5) (c : Cell) (a r : ℝ) (_hu : Continuous U) (x : ℝ) (z : ℂ) :
    HasDerivAt (fun w => U x*kernel p c a r w x)
      (-(z-RealCell c r a x)*(U x*kernel p c a r z x)) z := by
  have hh := (((((hasDerivAt_id' z).sub_const (RealCell c r a x:ℂ)).pow 2).div_const 2).neg.cexp)
  unfold kernel complexPhi
  convert ((hh.const_mul (unitFactor:ℂ)).mul_const (dens p x:ℂ)).const_mul (U x) using 1
  try any_goals (funext _; rfl)
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  ring

theorem entire (hp : p.σ = 5) (c : Cell) (a r : ℝ) (hl : left c a < right c a)
    (disc : Bool) (hu : Continuous U) :
    Differentiable ℂ (fun z => moment p c a r z disc U) := by
  have hh := c.hu
  have hf := continuous_dens hp
  refine since_compact hl (F:=fun z x => U x*kernel p c a r z x)
    (G:=fun z x => -(z-RealCell c r a x)*(U x*kernel p c a r z x))
    (fun z => hu.mul (kernel_cont hp c a r z)) ?_ (weighted hp c a r hu) disc
  unfold Function.uncurry kernel RealCell complexPhi val
  fun_prop

theorem Frame.analytic_den (h : Frame p C r a) (disc : Bool) (z : ℂ) :
    AnalyticAt ℂ (fun w => den p C a r w disc) z := by
  unfold den
  apply Finset.analyticAt_fun_sum
  intro i _
  simpa only [moment,one_mul,Kcell] using
    (entire h.sigma (C i) a r (h.ordered i) disc (U:=fun _ => 1) continuous_const).analyticAt z

theorem Frame.analytic_mean (h : Frame p C r a) (hm : m ≤ 12) (hz : |z.im| ≤ 0.083)
    (disc : Bool) : AnalyticAt ℂ (fun w => mean p C a r w disc) z := by
  unfold mean
  refine AnalyticAt.div ?_ (h.analytic_den disc z) (norm_pos_iff.mp (h.den_positive hm hz disc))
  unfold first
  apply Finset.analyticAt_fun_sum
  intro i _
  have he : Continuous (fun x => (RealCell (C i) r a x:ℂ)) := by
    have := (C i).hu
    unfold RealCell val
    fun_prop
  exact (entire h.sigma (C i) a r (h.ordered i) disc he).analyticAt z

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractFormula
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V11 V13.FixedPath Phase.Ellipse
set_option maxRecDepth 26000
set_option maxHeartbeats 12500000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a : ℝ} {z : ℂ}

def bulk (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (z : ℂ) (disc : Bool)
    (i : Fin (m+1)) :=
  moment p (C i) a r z disc (fun x =>
    testFactor true (mean p C a r z disc) z (RealCell (C i) r a x))

def side (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (z : ℂ) (disc : Bool)
    (i : Fin (m+1)) (x : ℝ) :=
  ((RealCell (C i) r a x:ℂ)-mean p C a r z disc)*kernel p (C i) a r z x

def both (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (z : ℂ) (disc : Bool) (k : Fin m) :=
  side p C a r z disc k.castSucc (right (C k.castSucc) a) -
    side p C a r z disc k.succ (left (C k.succ) a)

def relative (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (z : ℂ)
    (disc : Bool) (k : Fin m) (Q : Fin (m+1) → ℝ) (l : ℝ) (i : Fin (m+1)) :=
  ((∑ j, ((Q j-Q i:ℝ):ℂ)*bulk p C a r z disc j)+both p C a r z disc k) /
    den p C a r z disc / (l:ℂ)

theorem linearity (l b : ℝ) (disc : Bool) (h z : ℂ) {U K : ℝ → ℂ}
    (hu : Continuous U) (hk : Continuous K) :
    cumulative l b disc (fun x => testFactor true h z (U x)*K x) =
      (1-h*z)*cumulative l b disc K+
      (z+h)*cumulative l b disc (fun x => U x*K x)-
      cumulative l b disc (fun x => U x^2*K x) := by
  cases disc
  · have he : (fun x => testFactor true h z (U x)*K x) =
        fun x => (1-h*z)*K x+(z+h)*(U x*K x)-U x^2*K x := by
      funext x
      rw [testFactor,if_pos rfl];ring
    have hf : Continuous (fun x => (1-h*z)*K x) := continuous_const.mul hk
    have hg : Continuous (fun x => (z+h)*(U x*K x)) := continuous_const.mul (hu.mul hk)
    have hd : Continuous (fun x => U x^2*K x) := (hu.pow 2).mul hk
    simp only [cumulative,Bool.false_eq_true,if_false,he]
    erw [intervalIntegral.integral_sub ((hf.add hg).intervalIntegrable _ _)
      (hd.intervalIntegrable _ _),intervalIntegral.integral_add (hf.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  simp only [cumulative,if_true,Finset.mul_sum,←Finset.sum_add_distrib,
    ←Finset.sum_sub_distrib,testFactor]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Frame.bulk_analytic (h : Frame p C r a) (hm : m ≤ 12) (hz : |z.im| ≤ 0.083)
    (disc : Bool) (i : Fin (m+1)) :
    AnalyticAt ℂ (fun w => bulk p C a r w disc i) z := by
  let U := fun x => (RealCell (C i) r a x:ℂ)
  have hu : Continuous U := by
    have := (C i).hu
    unfold U RealCell val
    fun_prop
  have he : (fun w => bulk p C a r w disc i) =
      fun w => (1-mean p C a r w disc*w)*Kcell p (C i) a r w disc+
        (w+mean p C a r w disc)*moment p (C i) a r w disc U-
        moment p (C i) a r w disc (fun x => U x^2) := by
    funext w
    exact linearity _ _ disc _ w hu (kernel_cont h.sigma _ a r w)
  have hd : AnalyticAt ℂ (fun w => Kcell p (C i) a r w disc) z := by
    simpa only [moment,one_mul,Kcell] using
      (entire h.sigma (C i) a r (h.ordered i) disc (U:=fun _ => 1) continuous_const).analyticAt z
  have hh := h.analytic_mean hm hz disc
  rw [he]
  exact (((analyticAt_const.sub (hh.mul analyticAt_id)).mul hd).add
    ((analyticAt_id.add hh).mul ((entire h.sigma _ _ _ (h.ordered i) disc hu).analyticAt z))).sub
    ((entire h.sigma _ _ _ (h.ordered i) disc (hu.pow 2)).analyticAt z)

theorem Frame.side_analytic (h : Frame p C r a) (hm : m ≤ 12) (hz : |z.im| ≤ 0.083)
    (disc : Bool) (i : Fin (m+1)) (x : ℝ) :
    AnalyticAt ℂ (fun w => side p C a r w disc i x) z := by
  unfold side
  refine (analyticAt_const.sub (h.analytic_mean hm hz disc)).mul ?_
  apply Differentiable.analyticAt
  unfold kernel complexPhi
  fun_prop

theorem Frame.relative_analytic (h : Frame p C r a) (hm : m ≤ 12) (hz : |z.im| ≤ 0.083)
    (disc : Bool) (k : Fin m) (Q : Fin (m+1) → ℝ) {l : ℝ} (hl : 0 < l) (i : Fin (m+1)) :
    AnalyticAt ℂ (fun w => relative p C a r w disc k Q l i) z := by
  unfold relative both
  refine AnalyticAt.div (AnalyticAt.div ?_ (h.analytic_den disc z)
    (norm_pos_iff.mp (h.den_positive hm hz disc))) analyticAt_const
    (show (l:ℂ) ≠ 0 by exact_mod_cast hl.ne')
  refine AnalyticAt.add ?_ ((h.side_analytic hm hz disc _ _).sub (h.side_analytic hm hz disc _ _))
  apply Finset.analyticAt_fun_sum
  intro j _
  exact analyticAt_const.mul (h.bulk_analytic hm hz disc j)

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractIdentity
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V11 V13.FixedPath Phase.Ellipse
set_option maxRecDepth 26000
set_option maxHeartbeats 12500000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a y : ℝ}

theorem real_rule {l b : ℝ} (hl : l < b) {K : ℝ → ℂ} {f : ℝ → ℝ}
    (he : ∀ x, K x = (f x:ℂ)) :
    cumulative l b false K = ((∫ x in l..b, f x:ℝ):ℂ) := by
  change (∫ x in l..b, K x) = _
  rw [intervalIntegral.integral_of_le hl.le,intervalIntegral.integral_of_le hl.le]
  simp_rw [he]
  rw [integral_complex_ofReal]

theorem Frame.den_real (h : Frame p C r a) (y : ℝ) :
    den p C a r y false = (V13.Flow.total C (dens p) (y+r) 0 a:ℂ) := by
  rw [den,V13.Flow.total,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ =>
    real_rule (h.ordered i) (kernel_real p (C i) a r y)

theorem Frame.first_real (h : Frame p C r a) (y : ℝ) :
    first p C a r y false =
      ((V13.Flow.linear C (dens p) (y+r) 0 0 a-r*V13.Flow.total C (dens p) (y+r) 0 a:ℝ):ℂ) := by
  rw [first,V13.Flow.linear,V13.Flow.total,Finset.mul_sum,←Finset.sum_sub_distrib,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let c := C i
  have hu : Continuous (inside c (dens p) (y+r) 0 0 a) := by
    have := c.hu
    have hf := continuous_dens h.sigma
    unfold inside V13.Flow.density zed val gauss
    fun_prop
  have hv : Continuous (fun x => r*V13.Flow.density c (dens p) (y+r) 0 a x) :=
    continuous_const.mul (atom_cont h.sigma c a r y)
  rw [slab,slab,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub
    (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _)]
  apply real_rule (h.ordered i)
  intro x
  rw [kernel_real,←Complex.ofReal_mul,RealCell,inside,sub_zero,sub_mul]
  rfl

theorem Frame.mean_real (h : Frame p C r a) (y : ℝ) :
    mean p C a r y false = ((postAt C (dens p) a (y+r)-r:ℝ):ℂ) := by
  have hh := strictly_positive C (continuous_dens h.sigma) (fun _ => gaussianPDFReal_pos _ _ _ p.Vpos) (y+r) 0 a h.ordered
  rw [mean,h.first_real,h.den_real,←Complex.ofReal_div,sub_div,mul_div_cancel_right₀ _ hh.ne']
  rfl

theorem Frame.bulk_real (h : Frame p C r a) (y : ℝ) (i : Fin (m+1)) :
    bulk p C a r y false i =
      ((∫ x in left (C i) a..right (C i) a,
        V13.Flow.D (postAt C (dens p) a (y+r)) (y+r) (val (C i) a x)*dens p x:ℝ):ℂ) := by
  unfold bulk moment
  apply real_rule (h.ordered i)
  intro x
  simp only [h.mean_real,kernel_real,as_product,testFactor,if_pos rfl,RealCell,
    V13.Flow.D,show y-(val (C i) a x-r) = y+r-val (C i) a x by ring]
  push_cast
  ring

theorem Frame.side_real (h : Frame p C r a) (y : ℝ) (i : Fin (m+1)) (x : ℝ) :
    side p C a r y false i x =
      ((V13.Flow.E (postAt C (dens p) a (y+r)) (y+r) (val (C i) a x)*dens p x:ℝ):ℂ) := by
  rw [side,h.mean_real,kernel_real,as_product,RealCell,sub_sub_eq_add_sub,V13.Flow.E]
  push_cast
  ring

theorem Frame.both_real (h : Frame p C r a) (hj : Joined C) (y : ℝ) (k : Fin m) :
    both p C a r y false k = ((dens p (left (C k.succ) a) *
      jumpE C (y+r) (postAt C (dens p) a (y+r)) a k:ℝ):ℂ) := by
  rw [both,h.side_real,h.side_real,common_cut hj k a]
  unfold jumpE
  push_cast
  ring

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractSigmoid
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
set_option maxRecDepth 22000
set_option maxHeartbeats 8500000
set_option Elab.async false
variable {z : ℂ}

def den (z : ℂ) := Complex.exp z + Complex.exp (-z)
def sigma (z : ℂ) := Complex.exp z / den z
def slope (z : ℂ) := 2/(den z)^2
def atReal (x : ℝ) := 1/(1+Real.exp (-2*x))
def amp := Real.cos 0.070 ^ 2

theorem cosine : 0.9975 ≤ Real.cos 0.070 := by
  linarith only [Real.one_sub_sq_div_two_le_cos (x:=0.070)]

theorem amp_lower : 0.995 ≤ amp := by
  unfold amp
  linarith only [pow_le_pow_left₀ (by norm_num) cosine 2]

theorem amp_positive : 0 < amp := lt_of_lt_of_le (by norm_num) amp_lower

theorem expand (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by
  linarith only [Real.add_one_le_exp x,Real.add_one_le_exp (-x)]

theorem lower (hz : |z.im| ≤ 0.070) :
    (Real.exp z.re + Real.exp (-z.re))*Real.cos 0.070 ≤ ‖den z‖ := by
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z.im)
    (by linarith only [Real.pi_gt_three]) hz
  rw [Real.cos_abs] at hc
  refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm (den z)))
  rw [den,Complex.add_re,Complex.exp_re,Complex.exp_re,Complex.neg_re,
    Complex.neg_im,Real.cos_neg,←add_mul]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

theorem nonzero (hz : |z.im| ≤ 0.070) : den z ≠ 0 := by
  have hc : 0 < Real.cos 0.070 := lt_of_lt_of_le (by norm_num) cosine
  exact norm_pos_iff.mp ((mul_pos (by positivity) hc).trans_le (lower hz))

theorem slope_deriv (hz : |z.im| ≤ 0.070) : HasDerivAt sigma (slope z) z := by
  have h := (hasDerivAt_id' z).cexp
  have k := (hasDerivAt_id' z).neg.cexp
  have e : Complex.exp z * Complex.exp (-z) = 1 := by
    rw [←Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  unfold sigma slope den
  refine HasDerivAt.congr_deriv (h.div (h.add k) (nonzero hz)) (Eq.symm ?_)
  congr 1
  linear_combination -2 * e

theorem agrees (x : ℝ) : sigma x = (atReal x:ℂ) := by
  have h : 0 < Real.exp x + Real.exp (-x) := by positivity
  have he : Real.exp x * Real.exp (-2*x) = Real.exp (-x) := by
    rw [←Real.exp_add];ring_nf
  have hg : Real.exp x / (Real.exp x + Real.exp (-x)) = atReal x := by
    rw [atReal,div_eq_div_iff h.ne' (by positivity),mul_add,mul_one,one_mul,he]
  rw [←hg]
  simp only [sigma,den,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_neg,
    Complex.ofReal_exp]

theorem peak (hz : |z.im| ≤ 0.070) : amp*‖slope z‖ ≤ 1/2 := by
  have hc : 0 < Real.cos 0.070 := lt_of_lt_of_le (by norm_num) cosine
  have he := (mul_le_mul_of_nonneg_right (expand z.re) hc.le).trans (lower hz)
  have hs := pow_le_pow_left₀ (by positivity) he 2
  rw [slope,norm_div,norm_pow,Complex.norm_ofNat,←mul_div_assoc,
    div_le_iff₀ (pow_pos (norm_pos_iff.mpr (nonzero hz)) _),amp]
  linarith only [hs]

theorem tail (hz : |z.im| ≤ 0.070) : amp*‖slope z‖ ≤ 2*Real.exp (-2*|z.re|) := by
  have hc : 0 < Real.cos 0.070 := lt_of_lt_of_le (by norm_num) cosine
  have hu : Real.exp |z.re| ≤ Real.exp z.re + Real.exp (-z.re) := by
    rcases le_total 0 z.re with h|h
    · rw [abs_of_nonneg h];exact le_add_of_nonneg_right (by positivity)
    rw [abs_of_nonpos h];exact le_add_of_nonneg_left (by positivity)
  have he := (mul_le_mul_of_nonneg_right hu hc.le).trans (lower hz)
  have hs := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,←Real.exp_nat_mul] at hs
  norm_num only [Nat.cast_ofNat] at hs
  rw [slope,norm_div,norm_pow,Complex.norm_ofNat,←mul_div_assoc,neg_mul,Real.exp_neg,
    ←div_eq_mul_inv,div_le_div_iff₀ (pow_pos (norm_pos_iff.mpr (nonzero hz)) _)
      (Real.exp_pos _),amp]
  linarith only [hs]

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end

-- V14NewGramAbstractSpacing
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
set_option maxRecDepth 19000
set_option maxHeartbeats 8500000
set_option Elab.async false
variable {n : ℕ} {b : Fin n → ℝ} {x : ℝ} {k j : Fin n}

def Spaced (b : Fin n → ℝ) := Monotone (fun i => b i - 5.99*(i.val:ℝ))

theorem adjacent (b : Fin (n+1) → ℝ)
    (h : ∀ i : Fin n, 5.99 < b i.succ - b i.castSucc) : Spaced b := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  simp only [Fin.val_succ,show i.castSucc.val = i.val from rfl,Nat.cast_add,Nat.cast_one]
  linarith only [h i]

theorem Spaced.sorted (h : Spaced b) : Monotone b := by
  intro i j hij
  have hc : (i.val:ℝ) ≤ j.val := by exact_mod_cast (show i.val ≤ j.val from hij)
  have hu := h hij
  dsimp only at hu
  linarith only [hc,hu]

theorem Spaced.right (h : Spaced b)
    (hk : ∀ i, |x-b k| ≤ |x-b i|) (hj : k < j) :
    2.995 + 5.99*((j.val-(k.val+1):ℕ):ℝ) ≤ |x-b j| := by
  let q : Fin n := ⟨k.val+1,by omega⟩
  have hq := h (show k ≤ q by change k.val ≤ k.val+1;omega)
  have hr := h (show q ≤ j by change k.val+1 ≤ j.val;omega)
  have eq : (q.val:ℝ) = k.val+1 := by simp [q]
  dsimp only at hq hr
  rw [eq] at hq hr
  have hu := hk q
  have hx : x ≤ b q := by
    apply le_of_not_gt; intro he
    rw [abs_of_pos (sub_pos.mpr he)] at hu
    linarith only [hu,hq,le_abs_self (x-b k)]
  rw [abs_of_nonpos (sub_nonpos.mpr hx)] at hu
  rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  linarith only [hq,hr,hu,le_abs_self (x-b k),neg_le_abs (x-b j)]

theorem Spaced.left (h : Spaced b)
    (hk : ∀ i, |x-b k| ≤ |x-b i|) (hj : j < k) :
    2.995 + 5.99*((k.val-(j.val+1):ℕ):ℝ) ≤ |x-b j| := by
  let q : Fin n := ⟨k.val-1,by omega⟩
  have hq := h (show q ≤ k by change k.val-1 ≤ k.val;omega)
  have hr := h (show j ≤ q by change j.val ≤ k.val-1;omega)
  have eq : (q.val:ℝ) = k.val-1 := by
    dsimp only [q]
    rw [Nat.cast_sub (by omega),Nat.cast_one]
  dsimp only at hq hr
  rw [eq] at hq hr
  have hu := hk q
  have hx : b q ≤ x := by
    apply le_of_not_gt; intro he
    rw [abs_of_neg (sub_neg.mpr he)] at hu
    linarith only [hu,hq,neg_le_abs (x-b k)]
  rw [abs_of_nonneg (sub_nonneg.mpr hx)] at hu
  rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  linarith only [hq,hr,hu,neg_le_abs (x-b k),le_abs_self (x-b j)]

def first := Real.exp (-5.99)
def ratio := Real.exp (-11.98)
def sumCap := 1/2 + 4*first/(1-ratio)

theorem ratio_lt : ratio < 1 := Real.exp_lt_one_iff.mpr (by norm_num)

theorem first_size : first ≤ 0.004 := by
  have he : 2.7^5 ≤ Real.exp ((5:ℕ)*1) :=
    (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 5).trans_eq
      (Real.exp_nat_mul 1 5).symm
  have hh : 250 ≤ Real.exp (5.99) := by
    rw [show (5.99:ℝ) = (5:ℕ)*1 + 0.99 by norm_num,Real.exp_add]
    exact le_trans (by norm_num) (mul_le_mul he (Real.add_one_le_exp 0.99)
      (by norm_num) (Real.exp_pos _).le)
  rw [first,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith only [hh]

theorem constant : 0.341/amp * sumCap < 0.18 := by
  have hr : ratio ≤ 0.004 := (Real.exp_le_exp.mpr (by norm_num : (-11.98:ℝ) ≤ -5.99)).trans first_size
  have hd : 0 < 1-ratio := sub_pos.mpr ratio_lt
  have h : 4*first/(1-ratio) ≤ 0.017 := by
    rw [div_le_iff₀ hd]
    linarith only [hr,first_size]
  rw [sumCap,div_mul_eq_mul_div,div_lt_iff₀ amp_positive]
  linarith only [amp_lower,h]

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end

-- V14NewGramAbstractTails
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
set_option maxRecDepth 19000
set_option maxHeartbeats 9200000
set_option Elab.async false
variable {n : ℕ} {b : Fin n → ℝ} {z : ℂ}

theorem ray (hz : |z.im| ≤ 0.070) (S : Finset (Fin n)) (r : Fin n → ℕ)
    (hi : Set.InjOn r ↑S) (hd : ∀ i ∈ S, 2.995 + 5.99*(r i:ℝ) ≤ |z.re-b i|) :
    (∑ i ∈ S, amp*‖slope (z-b i)‖) ≤ 2*first*(1-ratio)⁻¹ := by
  have hr : 0 < ratio := Real.exp_pos _
  have hf : 0 < first := Real.exp_pos _
  have hg := (hasSum_geometric_of_lt_one hr.le ratio_lt).mul_left (2*first)
  refine le_trans ?_ ((hg.summable.sum_le_tsum (S.image r)
    (fun k _ => show 0 ≤ 2*first*ratio^k by positivity)).trans_eq hg.tsum_eq)
  rw [Finset.sum_image hi]
  refine Finset.sum_le_sum fun i h => ?_
  have hz' : |(z-b i).im| ≤ 0.070 := by simpa using hz
  refine (tail hz').trans ?_
  rw [Complex.sub_re,Complex.ofReal_re,first,ratio,←Real.exp_nat_mul,mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  exact Real.exp_le_exp.mpr (by linarith only [hd i h])

theorem whole [NeZero n] (hb : Spaced b) (hz : |z.im| ≤ 0.070) :
    (∑ i, amp*‖slope (z-b i)‖) ≤ sumCap := by
  obtain ⟨k,hk,hu⟩ := Finset.univ.exists_min_image (fun i => |z.re-b i|) Finset.univ_nonempty
  have h : ∀ i, |z.re-b k| ≤ |z.re-b i| := fun i => hu i (Finset.mem_univ i)
  let S := Finset.univ.erase k
  let l := S.filter (fun i => i < k)
  let r := S.filter (fun i => ¬i < k)
  have hl (i : Fin n) (hi : i ∈ l) : i < k := (Finset.mem_filter.mp hi).2
  have hr (i : Fin n) (hi : i ∈ r) : k < i := by
    obtain ⟨h₀,h₁⟩ := Finset.mem_filter.mp hi
    exact lt_of_le_of_ne (le_of_not_gt h₁) (Finset.mem_erase.mp h₀).1.symm
  have h₁ := ray (b:=b) hz l (fun i => k.val-(i.val+1)) (by
    intro i hi j hj h'
    have hi' := hl i hi
    have hj' := hl j hj
    dsimp only at h'
    omega) (fun i hi => hb.left h (hl i hi))
  have h₂ := ray (b:=b) hz r (fun i => i.val-(k.val+1)) (by
    intro i hi j hj h'
    have hi' := hr i hi
    have hj' := hr j hj
    dsimp only at h'
    omega) (fun i hi => hb.right h (hr i hi))
  have h₃ := peak (z:=z-b k) (by simpa using hz)
  rw [←Finset.sum_erase_add _ _ hk,←Finset.sum_filter_add_sum_filter_not S (fun i => i < k)]
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_
  unfold sumCap
  ring

theorem small [NeZero n] (hb : Spaced b) (hz : |z.im| ≤ 0.070)
    {v : Fin n → ℂ} (hv : ∀ i, ‖v i‖ ≤ 0.341) :
    ‖∑ i, v i*slope (z-b i)‖ < 0.18 := by
  have ha : 0 < amp := amp_positive
  apply lt_of_le_of_lt _ constant
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (whole hb hz) (by positivity))
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_mul,←mul_assoc,div_mul_cancel₀ _ ha.ne']
  exact mul_le_mul_of_nonneg_right (hv i) (norm_nonneg _)

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end

-- V14NewGramAbstractConvex
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
set_option maxRecDepth 19000
set_option maxHeartbeats 9500000
set_option Elab.async false
variable {n : ℕ} {b : Fin n → ℝ} {e : Fin (n+1) → ℝ}

def move (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (x : ℝ) :=
  e 0 + ∑ i, (e i.succ-e i.castSucc)*atReal (x-b i)
def realY (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (x : ℝ) := x+move b e x
def weight (s : Fin n → ℝ) (i : Fin (n+1)) :=
  Fin.cases (motive:=fun _ => ℝ) 1 s i - Fin.lastCases (motive:=fun _ => ℝ) 0 s i
def fractions (b : Fin n → ℝ) (x : ℝ) (i : Fin n) := atReal (x-b i)

theorem bounded (x : ℝ) : atReal x ∈ Icc (0:ℝ) 1 := by
  unfold atReal
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity),one_mul]
  exact le_add_of_nonneg_right (Real.exp_pos _).le

theorem ordered (h : Spaced b) (x : ℝ) : Antitone (fractions b x) := by
  intro i j hij
  unfold fractions atReal
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (add_le_add le_rfl (Real.exp_le_exp.mpr (by linarith only [h.sorted hij])))

theorem nonnegative (h : Spaced b) (x : ℝ) (i : Fin (n+1)) :
    0 ≤ weight (fractions b x) i := by
  have up (k : Fin (n+1)) : Fin.lastCases (motive:=fun _ => ℝ) 0 (fractions b x) k ≤ 1 := by
    cases k using Fin.lastCases with
    | last => simp
    | cast j => simpa [fractions] using (bounded (x-b j)).2
  unfold weight
  rw [sub_nonneg]
  cases i using Fin.cases with
  | zero => rw [Fin.cases_zero];exact up _
  | succ j =>
    rw [Fin.cases_succ]
    cases n with
    | zero => exact Fin.elim0 j
    | succ m =>
      cases j using Fin.lastCases with
      | last =>
        rw [show (Fin.last m).succ = Fin.last (m+1) from rfl,Fin.lastCases_last]
        exact (bounded _).1
      | cast k =>
        rw [show k.castSucc.succ = k.succ.castSucc from rfl,Fin.lastCases_castSucc]
        exact ordered h x (Fin.castSucc_le_succ k)

theorem total (s : Fin n → ℝ) : ∑ i, weight s i = 1 := by
  simp only [weight,Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc (f:=fun i => Fin.lastCases (motive:=fun _ => ℝ) 0 s i)]
  simp

theorem convex (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (x : ℝ) :
    move b e x = ∑ i, e i * weight (fractions b x) i := by
  let s := fractions b x
  rw [show (∑ i, e i * weight s i) =
      (∑ i, e i * Fin.cases (motive:=fun _ => ℝ) 1 s i) - (∑ i, e i * Fin.lastCases (motive:=fun _ => ℝ) 0 s i) by
        simp only [weight,mul_sub,Finset.sum_sub_distrib]]
  rw [Fin.sum_univ_succ (f:=fun i => e i * Fin.cases (motive:=fun _ => ℝ) 1 s i),
    Fin.sum_univ_castSucc (f:=fun i => e i * Fin.lastCases (motive:=fun _ => ℝ) 0 s i)]
  simp only [Fin.cases_zero,Fin.cases_succ,Fin.lastCases_last,Fin.lastCases_castSucc,
    mul_one,mul_zero,add_zero,move,sub_mul,Finset.sum_sub_distrib,s,fractions]
  ring

theorem shifted (h : Spaced b) (he : ∀ i, |e i| ≤ 0.431) (x : ℝ) :
    |realY b e x - x| ≤ 0.431 := by
  rw [realY,add_sub_cancel_left,convex]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum
    (g:=fun i => 0.431 * weight (fractions b x) i) ?_) ?_)
  · intro i _
    rw [abs_mul,abs_of_nonneg (nonnegative h x i)]
    exact mul_le_mul_of_nonneg_right (he i) (nonnegative h x i)
  rw [←Finset.mul_sum,total,mul_one]

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end

-- V14NewGramAbstractTransform
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
set_option maxRecDepth 19000
set_option maxHeartbeats 9500000
set_option Elab.async false
variable {n : ℕ} {b : Fin n → ℝ} {e : Fin (n+1) → ℝ} {z w : ℂ}

def delta (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (z : ℂ) :=
  (e 0:ℂ) + ∑ i, ((e i.succ-e i.castSucc:ℝ):ℂ)*sigma (z-b i)
def Y (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (z : ℂ) := z + delta b e z
def change (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (z : ℂ) :=
  ∑ i, ((e i.succ-e i.castSucc:ℝ):ℂ)*slope (z-b i)
def jac (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (z : ℂ) := 1 + change b e z
def band := {z : ℂ | |z.im| ≤ 0.070}

structure Admissible (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) : Prop where
  spaced : Spaced b
  small : ∀ i, |e i| ≤ 0.431
  jump : ∀ i : Fin n, |e i.succ-e i.castSucc| ≤ 0.341

theorem band_convex : Convex ℝ band := by
  intro x hx y hy a b ha hb hab
  change |(a • x + b • y).im| ≤ 0.070
  simp only [Complex.add_im,Complex.smul_im,smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left (show |x.im| ≤ 0.070 from hx) ha)
    (mul_le_mul_of_nonneg_left (show |y.im| ≤ 0.070 from hy) hb)).trans_eq
    (by rw [←add_mul,hab,one_mul])

theorem real_delta (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (x : ℝ) :
    delta b e x = (move b e x:ℂ) := by
  unfold delta move
  simp only [Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Complex.ofReal_sub x,agrees]

theorem real_Y (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (x : ℝ) :
    Y b e x = (realY b e x:ℂ) := by
  rw [Y,real_delta,realY,Complex.ofReal_add]

theorem delta_deriv (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (hz : z ∈ band) :
    HasDerivAt (delta b e) (change b e z) z := by
  have hs (i : Fin n) : HasDerivAt (fun v : ℂ =>
      ((e i.succ-e i.castSucc:ℝ):ℂ)*sigma (v-b i))
      (((e i.succ-e i.castSucc:ℝ):ℂ)*slope (z-b i)) z := by
    have h₀ : |(z-b i).im| ≤ 0.070 := by simpa using (show |z.im| ≤ 0.070 from hz)
    simpa only [mul_one,Function.comp_def] using
      (((slope_deriv h₀).comp z ((hasDerivAt_id' z).sub_const (b i:ℂ))).const_mul
        ((e i.succ-e i.castSucc:ℝ):ℂ))
  exact (HasDerivAt.fun_sum (u:=Finset.univ)
    (A:= fun i => fun v => ((e i.succ-e i.castSucc:ℝ):ℂ)*sigma (v-b i))
      (fun i _ => hs i)).const_add _

theorem derivative (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (hz : z ∈ band) :
    HasDerivAt (Y b e) (jac b e z) z :=
  (hasDerivAt_id' z).add (delta_deriv b e hz)

variable [NeZero n]

theorem Admissible.size (h : Admissible b e) (hz : z ∈ band) :
    ‖change b e z‖ < 0.18 :=
  Logistic.small h.spaced hz (v:=fun i => ((e i.succ-e i.castSucc:ℝ):ℂ))
    (fun i => by simpa only [Complex.norm_real,Real.norm_eq_abs] using h.jump i)

theorem Admissible.jacobian (h : Admissible b e) (hz : z ∈ band) :
    ‖jac b e z - 1‖ < 0.18 ∧ 0.82 < (jac b e z).re ∧ ‖jac b e z‖ < 1.18 := by
  have hu := h.size hz
  rw [jac,add_sub_cancel_left,Complex.add_re,Complex.one_re]
  refine ⟨hu,?_,(norm_add_le _ _).trans_lt ?_⟩
  · linarith only [neg_le_abs (change b e z).re,Complex.abs_re_le_norm (change b e z),hu]
  rw [norm_one]; linarith only [hu]

theorem Admissible.lip (h : Admissible b e) (hz : z ∈ band) (hw : w ∈ band) :
    ‖delta b e z-delta b e w‖ ≤ 0.18*‖z-w‖ :=
  band_convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f':=change b e)
    (fun _ ht => (delta_deriv b e ht).hasDerivWithinAt) (fun _ ht => (h.size ht).le) hw hz

theorem Admissible.imaginary (h : Admissible b e) (hz : z ∈ band) :
    |(Y b e z).im| < 0.083 := by
  have hw : (z.re:ℂ) ∈ band := by norm_num [band]
  have hu := h.lip hz hw
  have he : z-(z.re:ℂ) = z.im*Complex.I := by
    linear_combination -(Complex.re_add_im z)
  rw [real_delta,he,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one] at hu
  have hm := (Complex.abs_im_le_norm _).trans hu
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hm
  rw [Y,Complex.add_im]
  exact (abs_add_le _ _).trans_lt (by linarith only [hm,show |z.im| ≤ 0.070 from hz])

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end

-- V14NewGramAbstractSubstitute
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
set_option maxRecDepth 19000
set_option maxHeartbeats 9500000
set_option Elab.async false
variable {n : ℕ} {b : Fin n → ℝ} {e : Fin (n+1) → ℝ} {c x y : ℝ}

def line (c x : ℝ) : ℂ := x+(c:ℂ)*Complex.I
def traceY (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (c x : ℝ) := (Y b e (line c x)).re
def speed (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (c x : ℝ) := (jac b e (line c x)).re

theorem inside (hc : |c| ≤ 0.070) (x : ℝ) : line c x ∈ band := by
  simpa [line,band] using hc

theorem zero (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (x : ℝ) :
    traceY b e 0 x = realY b e x := by simp [traceY,line,real_Y]

theorem horizontal (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (hc : |c| ≤ 0.070) (x : ℝ) :
    HasDerivAt (traceY b e c) (speed b e c x) x := by
  have hh := (derivative b e (inside hc x)).comp (x:ℂ)
    ((hasDerivAt_id' (x:ℂ)).add_const ((c:ℂ)*Complex.I))
  rw [mul_one] at hh
  exact hh.real_of_complex

variable [NeZero n]

theorem Admissible.progress (h : Admissible b e) (hc : |c| ≤ 0.070) (x : ℝ) :
    0.82 < speed b e c x ∧ speed b e c x < 1.18 :=
  ⟨(h.jacobian (inside hc x)).2.1, (le_abs_self _).trans_lt
    ((Complex.abs_re_le_norm _).trans_lt (h.jacobian (inside hc x)).2.2)⟩

theorem Admissible.shift (h : Admissible b e) (hc : |c| ≤ 0.070) (x : ℝ) :
    |traceY b e c x - x| ≤ 0.444 := by
  have hu := h.lip (inside hc x) (inside (show |(0:ℝ)| ≤ 0.070 by norm_num) x)
  have hh := (Complex.abs_re_le_norm _).trans hu
  have hv : |move b e x| ≤ 0.431 := by
    simpa [realY] using shifted h.spaced h.small x
  rw [show line 0 x = (x:ℂ) by simp [line],real_delta,Complex.sub_re,Complex.ofReal_re,
    show line c x - (x:ℂ) = (c:ℂ)*Complex.I by simp [line],
    norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one] at hh
  rw [traceY,Y,Complex.add_re,show (line c x).re = x by simp [line],add_sub_cancel_left]
  linarith only [hh,hv,hc,abs_sub_abs_le_abs_sub (delta b e (line c x)).re (move b e x)]

theorem Admissible.difference (h : Admissible b e) (hc : |c| ≤ 0.070) (hxy : x ≤ y) :
    0.82*(y-x) ≤ traceY b e c y - traceY b e c x ∧
    traceY b e c y - traceY b e c x ≤ 1.18*(y-x) := by
  have hu := h.lip (inside hc y) (inside hc x)
  have hh := (Complex.abs_re_le_norm _).trans hu
  rw [Complex.sub_re,show line c y - line c x = ((y-x:ℝ):ℂ) by
    rw [line,line,add_sub_add_right_eq_sub,Complex.ofReal_sub],Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hxy),abs_le] at hh
  simp only [traceY,Y,Complex.add_re,show ∀ t, (line c t).re = t from fun t => by simp [line]]
  constructor <;> linarith only [hh.1,hh.2]

theorem Admissible.bijective (h : Admissible b e) (hc : |c| ≤ 0.070) :
    Function.Bijective (traceY b e c) := by
  have hm : StrictMono (traceY b e c) := fun _ _ hxy =>
    sub_pos.mp ((mul_pos (by norm_num) (sub_pos.mpr hxy)).trans_le (h.difference hc hxy.le).1)
  have hs : Continuous (traceY b e c) :=
    continuous_iff_continuousAt.mpr fun x => (horizontal b e hc x).continuousAt
  refine ⟨hm.injective,?_⟩
  intro y
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show y-1 ≤ y+1 by linarith) hs.continuousOn
    (show y ∈ Icc (traceY b e c (y-1)) (traceY b e c (y+1)) from
      ⟨by linarith only [(abs_le.mp (h.shift hc (y-1))).2],
       by linarith only [(abs_le.mp (h.shift hc (y+1))).1]⟩)
  exact ⟨x,hx⟩

theorem Admissible.substitution (h : Admissible b e) (hc : |c| ≤ 0.070) (F : ℝ → ℝ) :
    (∫ y, F y) = ∫ x, speed b e c x * F (traceY b e c x) := by
  have hd : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt (traceY b e c) (speed b e c x) univ x :=
    fun x _ => (horizontal b e hc x).hasDerivWithinAt
  have he := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd
    (h.bijective hc).injective.injOn F
  have hs (x : ℝ) : |speed b e c x| = speed b e c x :=
    abs_of_pos (lt_trans (by norm_num) (h.progress hc x).1)
  simpa only [image_univ,(h.bijective hc).surjective.range_eq,hs,smul_eq_mul,setIntegral_univ]
    using he

theorem Admissible.real_substitution (h : Admissible b e) (F : ℝ → ℝ) :
    (∫ y, F y) = ∫ x : ℝ, (jac b e x).re * F (realY b e x) := by
  simpa [zero,speed,line] using h.substitution (show |(0:ℝ)| ≤ 0.070 by norm_num) F

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end

-- V14NewGramAbstractEdge
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
open Parameters V11 V13.Flow V13.FixedPath V13.Discrete
set_option maxRecDepth 26000
set_option maxHeartbeats 10500000
set_option Elab.async false
variable {x d : ℝ}

def edge (x : ℝ) := (1+|x|)*Real.exp (0.001*x^2)*gauss x
def comparable (x : ℝ) := (1.003/40000)*polyMajor 0 (0.9988*x)

theorem edge_positive (x : ℝ) : 0 < edge x := by
  exact mul_pos (by positivity) (bell_positive _)

theorem edge_bound (x : ℝ) : edge x ≤ comparable x := by
  have he : Real.exp (0.001*x^2)*gauss x ≤ gauss (0.9988*x) := by
    rw [gauss,gauss,mul_left_comm,←Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [sq_nonneg x])) norm_pos.le
  rw [edge,comparable,poly_eq,sub_zero,mul_assoc,←mul_assoc (1.003/40000)]
  refine mul_le_mul ?_ he (by exact mul_nonneg (Real.exp_pos _).le (bell_positive _).le)
    (by positivity)
  have h := sq_nonneg (|x|-1)
  rw [sub_sq,sq_abs] at h
  linarith only [h,sq_nonneg x]

theorem integral : Integrable edge ∧ (∫ x, edge x) ≤ 2.01 := by
  have h : (∫ x, comparable x) = (1.003/40000)*(|((0.9988:ℝ)⁻¹)| * 80000) := by
    unfold comparable
    rw [integral_const_mul,Measure.integral_comp_mul_left (polyMajor 0) (0.9988:ℝ),
      (major_integral 0).2,smul_eq_mul]
  have hn : Integrable comparable := by
    by_contra he
    rw [integral_undef he] at h
    norm_num at h
  have he : Continuous edge := by unfold edge gauss;fun_prop
  have hh : Integrable edge := hn.mono' he.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_pos (edge_positive _)]
    exact edge_bound x)
  exact ⟨hh,(integral_mono hh hn (fun x => edge_bound x)).trans (by rw [h,abs_of_pos (by positivity)];norm_num)⟩

theorem major (hd : |x-d| ≤ 46) :
    edge d ≤ (10*Real.exp 1600)*Real.exp (-(x^2/4)) := by
  have he : 1+|d| ≤ 10*Real.exp (0.1*d^2) := by
    have hh := sq_nonneg (|d|-1)
    rw [sub_sq,sq_abs] at hh
    linarith only [Real.add_one_le_exp (0.1*d^2),hh,sq_nonneg d]
  have hu : gauss d ≤ Real.exp (-(d^2/2)) :=
    mul_le_of_le_one_left (Real.exp_pos _).le (by linarith only [normal_hull.2])
  have hx := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hx
  refine (mul_le_mul (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
    hu (bell_positive _).le (by positivity)).trans ?_
  rw [mul_assoc,mul_assoc,mul_assoc,←Real.exp_add,←Real.exp_add,←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [hx,sq_nonneg (d-2*(x-d)),sq_nonneg d])) (by norm_num)

theorem edge_tail (hd : 11.1 + (|x|-57) ≤ |d|) (hx : 57 ≤ |x|) :
    edge d ≤ (13/(2.718:ℝ)^61)*Real.exp (-(11*(|x|-57))) := by
  have he : 1+|d| ≤ 13*Real.exp ((|d|-11.1)/13) := by
    linarith only [Real.add_one_le_exp ((|d|-11.1)/13),hd,hx]
  have hu : gauss d ≤ Real.exp (-(d^2/2)) :=
    mul_le_of_le_one_left (Real.exp_pos _).le (by linarith only [normal_hull.2])
  have hs := sq_nonneg (|d|-11.1)
  rw [sub_sq,sq_abs] at hs
  refine (mul_le_mul (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
    hu (bell_positive _).le (by positivity)).trans ?_
  have ha : Real.exp (-61) ≤ ((2.718:ℝ)^61)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by simpa using exp_lower_nat 61)
  rw [mul_assoc,mul_assoc,div_eq_mul_inv (13:ℝ),mul_assoc,←Real.exp_add,←Real.exp_add]
  refine mul_le_mul_of_nonneg_left (le_trans ?_
    (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le)) (by norm_num)
  rw [←Real.exp_add,Real.exp_le_exp]
  linarith only [hs,hx,hd]

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end

-- V14NewGramAbstractStrip
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
open Parameters V11 V13.Flow V13.FixedPath V13.Discrete
set_option maxRecDepth 26000
set_option maxHeartbeats 11500000
set_option Elab.async false
variable {n : ℕ} {b : Fin n → ℝ} {e : Fin (n+1) → ℝ} {C x u t : ℝ} {F : ℂ → ℂ}

structure Tested (b : Fin n → ℝ) (e : Fin (n+1) → ℝ)
    (F : ℂ → ℂ) (C u : ℝ) : Prop where
  map : Admissible b e
  positive : 0 < C
  test : |u| ≤ 45.4
  analytic : ∀ z ∈ band, AnalyticAt ℂ F z
  bound : ∀ z ∈ band, ‖F z‖ ≤ 1.18*270*C*edge ((Y b e z).re-u)

theorem edge_ne : (∫ x, edge x) ≠ 0 := by
  intro hz
  have h := (integral_eq_zero_iff_of_nonneg (fun x => (edge_positive x).le) integral.1).mp hz
  obtain ⟨x,hx⟩ := h.exists
  exact (edge_positive x).ne' hx

variable [NeZero n]

theorem Admissible.edge_line (h : Admissible b e) (ht : |t| ≤ 0.070) (u : ℝ) :
    Integrable (fun x => speed b e t x * edge (traceY b e t x-u)) ∧
    (∫ x, speed b e t x * edge (traceY b e t x-u)) ≤ 2.01 := by
  have he := h.substitution ht (fun y => edge (y-u))
  rw [integral_sub_right_eq_self] at he
  refine ⟨?_,he.symm.trans_le integral.2⟩
  by_contra hn
  exact edge_ne (he.trans (integral_undef hn))

theorem Tested.plane (h : Tested b e F C u) (ht : |t| ≤ 0.070) :
    Integrable (fun x => F (line t x)) ∧ (∫ x, ‖F (line t x)‖) ≤ 1000*C := by
  have hc : Continuous (fun x => F (line t x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ContinuousAt.comp (f:=line t) (g:=F) (h.analytic _ (inside ht x)).continuousAt
      (by unfold line;fun_prop)
  obtain ⟨hi,hu⟩ := h.map.edge_line ht u
  have hh : 0 < C := h.positive
  have hd : ∀ᵐ x ∂volume, ‖F (line t x)‖ ≤
      400*C*(speed b e t x*edge (traceY b e t x-u)) := by
    refine ae_of_all _ fun x => (h.bound _ (inside ht x)).trans ?_
    rw [←mul_assoc (400*C)]
    apply mul_le_mul_of_nonneg_right _ (edge_positive _).le
    linarith only [mul_lt_mul_of_pos_left (h.map.progress ht x).1 hh,hh]
  have he := hi.const_mul (400*C)
  have hg := he.mono' hc.aestronglyMeasurable hd
  refine ⟨hg,(integral_mono_ae hg.norm he hd).trans ?_⟩
  rw [integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left hu hh.le,hh]

theorem Tested.decay (h : Tested b e F C u) (ht : |t| ≤ 0.070) (x : ℝ) :
    ‖F (line t x)‖ ≤ (1.18*270*C*(10*Real.exp 1600))*Real.exp (-(x^2/4)) := by
  have hh : 0 < C := h.positive
  have hd : |x-(traceY b e t x-u)| ≤ 46 := by
    rw [show x-(traceY b e t x-u) = u-(traceY b e t x-x) by ring]
    exact (abs_sub _ _).trans ((add_le_add h.test (h.map.shift ht x)).trans (by norm_num))
  exact (h.bound _ (inside ht x)).trans ((mul_le_mul_of_nonneg_left (major hd)
    (by positivity : 0 ≤ 1.18*270*C)).trans_eq (by ring))

theorem Tested.band_estimate (h : Tested b e F C u) :
    Band F (1/0.070) (1000*C) (1.18*270*C*(10*Real.exp 1600)) where
  large := by norm_num
  pos := mul_pos (by norm_num) h.positive
  decay := by have := h.positive;positivity
  analytic := by
    intro x t ht
    rw [one_div_one_div] at ht
    exact h.analytic _ (inside ht x)
  tail := by
    intro x t ht
    rw [one_div_one_div] at ht
    exact h.decay ht x
  bound := by
    intro t ht
    rw [one_div_one_div] at ht
    exact h.plane ht

omit [NeZero n] in
theorem Tested.tail (h : Tested b e F C u) (hC : C ≤ 1e14) (hx : 57 ≤ |x|) :
    ‖F x‖ ≤ 1e-8*Real.exp (-(11*(|x|-57))) := by
  have hs : |x-(realY b e x-u)| ≤ 45.831 := by
    rw [show x-(realY b e x-u) = u-(realY b e x-x) by ring]
    exact (abs_sub _ _).trans ((add_le_add h.test (shifted h.map.spaced h.map.small x)).trans
      (by norm_num))
  have hd : 11.1+(|x|-57) ≤ |realY b e x-u| := by
    linarith only [hs,abs_sub_abs_le_abs_sub x (realY b e x-u)]
  have hu := h.bound (x:ℂ) (by norm_num [band])
  rw [real_Y,Complex.ofReal_re] at hu
  refine hu.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hC (by norm_num))
    (edge_tail hd hx) (edge_positive _).le (by norm_num)).trans ?_)
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end

-- V14NewGramAbstractMesh
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
open Parameters V11 V13.Flow V13.FixedPath V13.Discrete
set_option maxRecDepth 26000
set_option maxHeartbeats 11500000
set_option Elab.async false
variable {H : ℕ} {k : ℤ}

def place (H : ℕ) (k : ℤ) := (k:ℝ)/H
def mesh (H : ℕ) := Finset.Icc (-(57*H):ℤ) (57*H)
def geo (b k : ℤ) := (0.93:ℝ)^(k+b).natAbs
def lattice (H : ℕ) (k : ℤ) := geo (-(57*H)) k + geo (57*H) k

theorem sum_geo (b : ℤ) : HasSum (geo b) (193/7) := by
  have hh := geometric_pair 1 0.93 (by norm_num) (by norm_num)
  have h := (Equiv.addRight b).hasSum_iff.mpr hh
  norm_num [Function.comp_def,Equiv.coe_addRight] at h
  unfold geo
  norm_num
  exact h

theorem sum_lattice (H : ℕ) : HasSum (lattice H) (386/7) := by
  simpa only [show (193:ℝ)/7+193/7=386/7 by norm_num] using!
    (sum_geo (-(57*H))).add (sum_geo (57*H))

theorem outside (hH : 0 < (H:ℝ)) (hk : k ∉ mesh H) : 57 < |place H k| := by
  by_contra! he
  apply hk
  rw [mesh,Finset.mem_Icc]
  rw [place,abs_le,le_div_iff₀ hH,div_le_iff₀ hH,neg_mul] at he
  exact_mod_cast he

theorem factor (hH : 0 < (H:ℝ)) (h₁ : (H:ℝ) ≤ 140) :
    Real.exp (-(11/(H:ℝ))) ≤ 0.93 := by
  have hu : 11/140 ≤ 11/(H:ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hH h₁
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith only [Real.add_one_le_exp (11/(H:ℝ)),hu]

theorem lattice_tail (hH : 0 < (H:ℝ)) (h₁ : (H:ℝ) ≤ 140) (hk : k ∉ mesh H) :
    Real.exp (-(11*(|place H k|-57))) ≤ lattice H k := by
  have hh (n : ℤ) (hn : 57 ≤ place H n) :
      Real.exp (-(11*(place H n-57))) ≤ geo (-(57*H)) n := by
    rw [place,le_div_iff₀ hH] at hn
    have hv : (0:ℝ) ≤ n+(-(57*H):ℤ) := by push_cast;linarith only [hn]
    have he : -(11*(place H n-57)) = ((n+(-(57*H):ℤ)).natAbs:ℝ)*(-(11/(H:ℝ))) := by
      rw [place,Nat.cast_natAbs,Int.cast_abs,Int.cast_add,abs_of_nonneg hv]
      push_cast
      field_simp
      ring_nf
    rw [he,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (factor hH h₁) _
  have h₂ := (outside hH hk).le
  unfold lattice
  rcases le_total 0 (place H k) with hs|hs
  · rw [abs_of_nonneg hs] at h₂ ⊢
    exact (hh _ h₂).trans (le_add_of_nonneg_right (by unfold geo;positivity))
  rw [abs_of_nonpos hs,←show place H (-k) = -place H k by simp [place,neg_div]] at h₂ ⊢
  have h₃ := hh _ h₂
  rw [geo,show -k+ -(57*H:ℤ) = -(k+57*H) by ring,Int.natAbs_neg] at h₃
  exact h₃.trans (le_add_of_nonneg_left (by unfold geo;positivity))

theorem infinite125 : 2*3e15/(Real.exp (2*Real.pi*125*0.070)-1) < 1e-8 := by
  have he : (2.718:ℝ)^54*(0.235+1)^4 ≤ Real.exp (2*Real.pi*125*0.070) := by
    refine le_trans (mul_le_mul (exp_lower_nat 54)
      (pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp 0.235) 4)
      (by norm_num) (by positivity)) ?_
    rw [←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
    norm_num
    linarith only [Real.pi_gt_d2]
  norm_num at he
  rw [div_lt_iff₀ (by linarith only [he] : (0:ℝ) < Real.exp (2*Real.pi*125*0.070)-1)]
  linarith only [he]

theorem infinite140 : 2*3e17/(Real.exp (2*Real.pi*140*0.070)-1) < 1e-8 := by
  have he := (exp_lower_nat 61).trans (Real.exp_le_exp.mpr
    (show (61:ℕ) ≤ 2*Real.pi*140*0.070 by norm_num;linarith only [Real.pi_gt_d2]))
  norm_num at he
  rw [div_lt_iff₀ (by linarith only [he] : (0:ℝ) < Real.exp (2*Real.pi*140*0.070)-1)]
  linarith only [he]

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end

-- V14NewGramAbstractFinite
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
open Parameters V11 V13.Flow V13.FixedPath V13.Discrete
set_option maxRecDepth 26000
set_option maxHeartbeats 11500000
set_option Elab.async false
variable {n H : ℕ} {b : Fin n → ℝ} {e : Fin (n+1) → ℝ} {A B C D u : ℝ} {F : ℂ → ℂ}

def term (F : ℂ → ℂ) (H : ℕ) (k : ℤ) := ((H:ℝ):ℂ)⁻¹ * F (place H k)
def observation (f : ℝ → ℝ) (H : ℕ) := (∑ k ∈ mesh H, f (place H k))/H

theorem grid_sum (h : Band F A B D) (hH : 0 < (H:ℝ)) :
    HasSum (term F H) (periodicSum F H 0) := by
  have hs := (grid_series h hH 0).hasSum
  unfold periodicSum
  simpa only [zero_add,V13.Discrete.scale,term,place] using! hs

theorem finite (H : ℕ) (f : ℤ → ℂ) :
    HasSum (fun k => if k ∈ mesh H then f k else 0) (∑ k ∈ mesh H, f k) := by
  have h := hasSum_sum_of_ne_finset_zero (L := .unconditional _) (s:=mesh H)
    (f:=fun k => if k ∈ mesh H then f k else (0:ℂ)) (fun _ hk => if_neg hk)
  rwa [Finset.sum_congr (s₂:=mesh H) (g:=f) rfl (fun k hk => if_pos hk)] at h

theorem finite_real (H : ℕ) (f : ℝ → ℝ) (hf : ∀ y : ℝ, F y = (f y:ℂ)) :
    ∑ k ∈ mesh H, term F H k = (observation f H:ℂ) := by
  rw [observation,Complex.ofReal_div,Complex.ofReal_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [term,hf,div_eq_mul_inv,mul_comm]

variable [NeZero n]

theorem Tested.omitted (h : Tested b e F C u) (hC : C ≤ 1e14)
    (h₁ : 125 ≤ (H:ℝ)) (h₂ : (H:ℝ) ≤ 140) :
    ‖periodicSum F H 0-(∑ k ∈ mesh H, term F H k)‖ < 1e-8 := by
  have hH : 0 < (H:ℝ) := lt_of_lt_of_le (by norm_num) h₁
  have hh := (grid_sum h.band_estimate hH).sub (finite H (term F H))
  have he := (sum_lattice H).mul_left (1e-8/(H:ℝ))
  refine lt_of_le_of_lt (hh.norm_le_of_bounded he ?_) ?_
  · intro k
    by_cases hk : k ∈ mesh H
    · rw [if_pos hk,sub_self,norm_zero]
      unfold lattice geo
      positivity
    rw [if_neg hk,sub_zero,term,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hH]
    have ht := (h.tail hC (outside hH hk).le).trans
      (mul_le_mul_of_nonneg_left (lattice_tail hH h₂ hk) (by norm_num))
    exact (mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hH.le)).trans_eq (by ring)
  rw [div_mul_eq_mul_div,div_lt_iff₀ hH]
  linarith only [h₁]

theorem Tested.unbounded (h : Tested b e F C u) (hH : 0 < H)
    (hs : 2*(1000*C)/(Real.exp (2*Real.pi*H*0.070)-1) < 1e-8) :
    ‖periodicSum F H 0 - ∫ y : ℝ, F y‖ < 1e-8 :=
  (trapezoid h.band_estimate (show 0 < (H:ℝ) by exact_mod_cast hH)
    (by norm_num : (0:ℝ)<0.070) (by norm_num)).trans_lt hs

theorem Tested.truncated (h : Tested b e F C u) (hC : C ≤ 1e14)
    (h₁ : 125 ≤ (H:ℝ)) (h₂ : (H:ℝ) ≤ 140)
    (hs : 2*(1000*C)/(Real.exp (2*Real.pi*H*0.070)-1) < 1e-8)
    {f : ℝ → ℝ} (hf : ∀ y : ℝ, F y = (f y:ℂ)) :
    |observation f H - ∫ y, f y| < 2e-8 := by
  have hH : 0 < H := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℝ) < 125) h₁)
  have he := h.unbounded hH hs
  simp_rw [hf] at he
  rw [integral_complex_ofReal] at he
  have hd := h.omitted hC h₁ h₂
  rw [norm_sub_rev,finite_real _ _ hf] at hd
  rw [←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sub]
  rw [←dist_eq_norm] at hd he ⊢
  exact (dist_triangle _ (periodicSum F H 0) _).trans_lt
    ((add_lt_add hd he).trans_le (by norm_num))

theorem twelve (h : Tested b e F 3e12 u) {f : ℝ → ℝ}
    (hf : ∀ y : ℝ, F y = (f y:ℂ)) :
    |observation f 125 - ∫ y, f y| < 2e-8 := by
  refine h.truncated (by norm_num) (by norm_num) (by norm_num) ?_ hf
  convert infinite125 using 1; norm_num

theorem thirteen (h : Tested b e F 1e14 u) {f : ℝ → ℝ}
    (hf : ∀ y : ℝ, F y = (f y:ℂ)) :
    |observation f 140 - ∫ y, f y| < 2e-8 := by
  refine h.truncated (by norm_num) (by norm_num) (by norm_num) ?_ hf
  have hs : 0 < Real.exp (2*Real.pi*140*0.070)-1 := by
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  rw [Nat.cast_ofNat]
  exact (div_le_div_of_nonneg_right (by norm_num) hs.le).trans_lt infinite140

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end

-- V14NewGramAbstractObserve
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
open Parameters V11 V13.Flow V13.FixedPath V13.Discrete
set_option maxRecDepth 26000
set_option maxHeartbeats 11500000
set_option Elab.async false
variable {n : ℕ} {b : Fin n → ℝ} {e : Fin (n+1) → ℝ} {C u : ℝ} {F : ℂ → ℂ} {z : ℂ}

def pull (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (F : ℂ → ℂ) (z : ℂ) :=
  jac b e z * F (Y b e z)
def sample (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (jac b e x).re * f (realY b e x)

theorem analytic_Y (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (hz : z ∈ band) :
    AnalyticAt ℂ (Y b e) z := by
  unfold Y delta
  refine analyticAt_id.add (analyticAt_const.add ?_)
  apply Finset.analyticAt_fun_sum
  intro i _
  refine analyticAt_const.mul ?_
  unfold sigma
  have he : |(z-b i).im| ≤ 0.070 := by simpa using (show |z.im| ≤ 0.070 from hz)
  refine AnalyticAt.div ?_ ?_ (nonzero he)
  · apply Differentiable.analyticAt;fun_prop
  apply Differentiable.analyticAt
  unfold den
  fun_prop

theorem analytic_jac (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (hz : z ∈ band) :
    AnalyticAt ℂ (jac b e) z := by
  unfold jac change
  refine analyticAt_const.add ?_
  apply Finset.analyticAt_fun_sum
  intro i _
  refine analyticAt_const.mul ?_
  unfold slope
  have he : |(z-b i).im| ≤ 0.070 := by simpa using (show |z.im| ≤ 0.070 from hz)
  refine AnalyticAt.div analyticAt_const ?_ (pow_ne_zero 2 (nonzero he))
  apply Differentiable.analyticAt
  unfold den
  fun_prop

theorem real_jac (b : Fin n → ℝ) (e : Fin (n+1) → ℝ) (x : ℝ) :
    ((jac b e x).re:ℂ) = jac b e x := by
  let s := fun t => (2:ℝ)/(Real.exp t + Real.exp (-t))^2
  have hs (t : ℝ) : slope t = (s t:ℂ) := by
    simp only [s,slope,den,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_add,
      Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_ofNat]
  have he : jac b e x = ((1 + ∑ i, (e i.succ-e i.castSucc)*s (x-b i):ℝ):ℂ) := by
    simp only [jac,change,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_sum,
      Complex.ofReal_mul,←Complex.ofReal_sub x,hs]
  rw [he,Complex.ofReal_re]

theorem pull_real (b : Fin n → ℝ) (e : Fin (n+1) → ℝ)
    {f : ℝ → ℝ} (hf : ∀ x : ℝ, F x = (f x:ℂ)) (x : ℝ) :
    pull b e F x = (sample b e f x:ℂ) := by
  rw [pull,sample,real_Y,hf,Complex.ofReal_mul,real_jac]

structure Strip (F : ℂ → ℂ) (C u : ℝ) : Prop where
  positive : 0 < C
  test : |u| ≤ 45.4
  analytic : ∀ z : ℂ, |z.im| < 0.083 → AnalyticAt ℂ F z
  bound : ∀ z : ℂ, |z.im| < 0.083 →
    ‖F z‖ ≤ 256*(1+|z.re-u|)*Real.exp 0.004*gauss (z.re-u)*(C*Real.exp (0.004*|z.re-u|))

theorem Strip.major (h : Strip F C u) (hz : |z.im| < 0.083) :
    ‖F z‖ ≤ 270*C*edge (z.re-u) := by
  have hc : 0 < C := h.positive
  let d := z.re-u
  have he : Real.exp 0.004*Real.exp (0.004*|d|) ≤ 1.01*Real.exp (0.001*d^2) := by
    have hh := sq_nonneg (|d|-2)
    rw [sub_sq,sq_abs] at hh
    rw [←Real.exp_add]
    refine le_trans (Real.exp_le_exp.mpr (show 0.004+0.004*|d| ≤ 0.008+0.001*d^2 by
      linear_combination 0.001*hh)) ?_
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right ((Real.exp_bound_div_one_sub_of_interval (by norm_num)
      (by norm_num)).trans (by norm_num)) (Real.exp_pos _).le
  refine (h.bound z hz).trans ?_
  have hv := mul_le_mul_of_nonneg_left he
    (mul_nonneg (show 0 ≤ 256*C*(1+|d|) by positivity) (bell_positive d).le)
  unfold edge
  unfold d at *
  linarith only [hv,show 0 ≤ C*(1+|z.re-u|)*Real.exp (0.001*(z.re-u)^2)*gauss (z.re-u)
    from mul_nonneg (by positivity) (bell_positive _).le]

variable [NeZero n]

theorem Strip.apply (h : Strip F C u) (g : Admissible b e) :
    Tested b e (pull b e F) C u := by
  refine ⟨g,h.positive,h.test,?_,?_⟩
  · intro z hz
    exact (analytic_jac b e hz).mul ((h.analytic _ (g.imaginary hz)).comp (analytic_Y b e hz))
  intro z hz
  rw [pull,norm_mul]
  exact (mul_le_mul (g.jacobian hz).2.2.le (h.major (g.imaginary hz)) (norm_nonneg _)
    (by norm_num)).trans_eq (by ring)

theorem Strip.fast (h : Strip F 3e12 u) (g : Admissible b e)
    {f : ℝ → ℝ} (hf : ∀ y : ℝ, F y = (f y:ℂ)) :
    |observation (sample b e f) 125 - ∫ y, f y| < 2e-8 := by
  rw [g.real_substitution]
  exact twelve (h.apply g) (pull_real b e hf)

theorem Strip.fine (h : Strip F 1e14 u) (g : Admissible b e)
    {f : ℝ → ℝ} (hf : ∀ y : ℝ, F y = (f y:ℂ)) :
    |observation (sample b e f) 140 - ∫ y, f y| < 2e-8 := by
  rw [g.real_substitution]
  exact thirteen (h.apply g) (pull_real b e hf)

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end
