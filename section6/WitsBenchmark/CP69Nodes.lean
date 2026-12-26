/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP68Integrals
public import WitsBenchmark.V14PhaseEllipseStripAnalytic_M
public import WitsBenchmark.V14PhaseEllipseCompare_M

@[expose] public section

-- V14NewGramAbstractCap
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V11 V13.FixedPath Phase.Ellipse Zone
set_option maxRecDepth 32000
set_option maxHeartbeats 18000000
set_option Elab.async false
variable {z h : ℂ} {u x y l C : ℝ}

theorem precise :
    (∀ i, 17*MovingPanels.D ≤ 1000000000 * Common.rawScale i) ∧
    (∀ k i, 17*MovingPanels.D ≤ 1000000000 * wideInt k i) ∧
    (∀ k i, 8*MovingPanels.D ≤ 1000000 * arcInt k i) := by decide +kernel

theorem sharp12 (k : Fin 32) (i : Fin 8) : 8e-6 ≤ arcLambda k i := by
  have ht : 8*(MovingPanels.D:ℝ) ≤ 1000000*(arcInt k i:ℝ) := by exact_mod_cast precise.2.2 k i
  rw [arcLambda,le_div_iff₀ MovingPanels.D_positive]
  linarith only [ht]

theorem sharpWide (k : Fin 4) (i : Fin 11) : 1.7e-8 ≤ wideLambda k i := by
  have ht : 17*(MovingPanels.D:ℝ) ≤ 1000000000*(wideInt k i:ℝ) := by exact_mod_cast precise.2.1 k i
  rw [wideLambda,le_div_iff₀ MovingPanels.D_positive]
  linarith only [ht]

theorem sharpLocal (i : Fin 11) : 1.7e-8 ≤ Common.lam i := by
  have ht : 17*(MovingPanels.D:ℝ) ≤ 1000000000*(Common.rawScale i:ℝ) := by exact_mod_cast precise.1 i
  rw [Common.lam,le_div_iff₀ MovingPanels.D_positive]
  linarith only [ht]

theorem differences (hh : ‖h‖ ≤ 198) (hz : |z.im| ≤ 0.083) (hu : |u| ≤ 45.4) :
    ‖(u:ℂ)-h‖ ≤ 244 ∧ ‖z-u‖ ≤ |z.re-u|+0.083 ∧ ‖z-u‖ ≤ |z.re|+46 := by
  have hd : ‖z-u‖ ≤ |z.re-u|+0.083 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
    linarith only [hz]
  refine ⟨(norm_sub_le _ _).trans ?_,hd,?_⟩
  · rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [hu,hh]
  linarith only [hd,abs_sub z.re u,hu]

theorem multiplier (hh : ‖h‖ ≤ 198) (hz : |z.im| ≤ 0.083) (hu : |u| ≤ 45.4) :
    ‖1+((u:ℂ)-h)*(z-u)‖ ≤ 1+256*(|z.re|+46) := by
  obtain ⟨he,_,hd⟩ := differences hh hz hu
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_mul]
  exact add_le_add le_rfl (mul_le_mul (he.trans (by norm_num)) hd (norm_nonneg _) (by norm_num))

theorem factors (hh : ‖h‖ ≤ 198) (hz : |z.im| ≤ 0.083) (hu : |u| ≤ 45.4)
    (q : Bool) : ‖testFactor q h z u‖ ≤ 256*(1+|z.re-u|) := by
  obtain ⟨he,hd,_⟩ := differences hh hz hu
  cases q
  · exact he.trans (by linarith only [abs_nonneg (z.re-u)])
  rw [testFactor,if_pos rfl]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_mul]
  linarith only [mul_le_mul he hd (norm_nonneg _) (by norm_num),abs_nonneg (z.re-u)]

theorem offset (hu : |u| ≤ 45.4) (y : ℝ) :
    damp y ≤ 1.24*(Real.exp (0.004*|y-u|)-0.002*|y-u|) := by
  have hg : Real.exp 0.192 ≤ 1.24 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have hd : 0.002*(|y|+50) ≤ 0.192+0.002*|y-u| := by
    linarith only [hu,abs_sub_abs_le_abs_sub y u]
  refine (Real.exp_le_exp.mpr hd).trans ?_
  rw [Real.exp_add]
  have hp : 0 ≤ 0.002*|y-u| := by positivity
  refine mul_le_mul hg ?_ (Real.exp_pos _).le (by norm_num)
  rw [show 0.004*|y-u| = 0.002*|y-u|+0.002*|y-u| by ring,Real.exp_add]
  nlinarith only [hp,Real.add_one_le_exp (0.002*|y-u|)]

theorem column_cap (hu : |u| ≤ 45.4) (hC : 1.7e6 ≤ C*l) (y : ℝ) :
    2.2*(1+256*(|y|+46)) + 256000*damp y ≤
      0.23*(C*l)*Real.exp (0.004*|y-u|) := by
  have hs := mul_le_mul_of_nonneg_right hC (Real.exp_pos (0.004*|y-u|)).le
  linarith only [hs,offset hu y,hu,abs_sub_abs_le_abs_sub y u,abs_nonneg (y-u),
    Real.add_one_le_exp (0.004*|y-u|)]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractRelSize
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V11 V13.FixedPath Phase.Ellipse
set_option maxRecDepth 26000
set_option maxHeartbeats 13500000
set_option Elab.async false
variable {m : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a x u l M : ℝ} {z : ℂ}
    {i : Fin (m+1)} {Q : Fin (m+1) → ℝ}

theorem Frame.bulk_size (h : Frame p C r a) (hm : m ≤ 12) (hz : |z.im| ≤ 0.083)
    (disc : Bool) (i : Fin (m+1)) :
    ‖bulk p C a r z disc i‖ ≤
      (1+256*(|z.re|+46))*(inflate z * part p (C i) a r z.re disc) := by
  apply h.bound
  · have := (C i).hu
    unfold testFactor RealCell val
    simp only [if_true]
    fun_prop
  intro x hx
  exact multiplier (h.mean_bound hm hz disc).le hz (h.bounds.support i a h.time x hx a h.time).1.le

theorem Frame.side_size (h : Frame p C r a) (hm : m ≤ 12) (hz : |z.im| ≤ 0.083)
    (disc : Bool) (hx : x = left (C i) a ∨ x = right (C i) a) :
    ‖side p C a r z disc i x‖ ≤
      128000*damp z.re*(inflate z * evidence p C a r z.re disc) := by
  have h₀ : x ∈ Icc (left (C i) a) (right (C i) a) := by
    rcases hx with h₁|h₁
    · exact h₁.symm ▸ left_mem_Icc.mpr (h.ordered i).le
    exact h₁.symm ▸ right_mem_Icc.mpr (h.ordered i).le
  have hw := (differences (h.mean_bound hm hz disc).le hz
    (h.bounds.support i a h.time x h₀ a h.time).1.le).1
  have hu : ‖kernel p (C i) a r z x‖ ≤ inflate z * (500*damp z.re * evidence p C a r z.re disc) :=
    (kernel_norm p (C i) a r z x).trans_le (mul_le_mul_of_nonneg_left (h.sided hx z.re disc)
      (Real.exp_pos _).le)
  rw [side,norm_mul]
  exact (mul_le_mul (hw.trans (by norm_num : (244:ℝ) ≤ 256)) hu
    (norm_nonneg _) (by norm_num)).trans_eq (by ring)

theorem Frame.both_size (h : Frame p C r a) (hm : m ≤ 12) (hz : |z.im| ≤ 0.083)
    (disc : Bool) (k : Fin m) :
    ‖both p C a r z disc k‖ ≤ 256000*damp z.re*(inflate z * evidence p C a r z.re disc) :=
  (norm_sub_le _ _).trans ((add_le_add
    (h.side_size hm hz disc (i:=k.castSucc) (Or.inr rfl))
    (h.side_size hm hz disc (i:=k.succ) (Or.inl rfl))).trans_eq (by ring))

theorem Frame.body_size (h : Frame p C r a) (hm : m ≤ 12) (hz : |z.im| ≤ 0.083)
    (disc : Bool) (hq : ∀ i, |Q i| ≤ 1.1) (i : Fin (m+1)) :
    ‖∑ j, ((Q j-Q i:ℝ):ℂ)*bulk p C a r z disc j‖ ≤
      2.2*(1+256*(|z.re|+46))*(inflate z * evidence p C a r z.re disc) := by
  rw [evidence,Finset.mul_sum,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul ((abs_sub _ _).trans
    ((add_le_add (hq j) (hq i)).trans (by norm_num))) (h.bulk_size hm hz disc j)
    (norm_nonneg _) (by norm_num)

theorem Frame.relative_size (h : Frame p C r a) (hm : m ≤ 12) (hz : |z.im| ≤ 0.083)
    (disc : Bool) (k : Fin m) (hq : ∀ i, |Q i| ≤ 1.1)
    (hl : 0 < l) (hM : 1.7e6 ≤ M*l) (i : Fin (m+1)) (hu : |u| ≤ 45.4) :
    ‖relative p C a r z disc k Q l i‖ ≤ M*Real.exp (0.004*|z.re-u|) := by
  have hp : 0 < M*l := lt_of_lt_of_le (by norm_num) hM
  have hn : 0 ≤ inflate z * evidence p C a r z.re disc :=
    mul_nonneg (Real.exp_pos _).le (h.real_nonneg z.re disc)
  rw [relative,norm_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl,
    div_le_iff₀ hl,div_le_iff₀ (h.den_positive hm hz disc)]
  refine (norm_add_le _ _).trans ((add_le_add (h.body_size hm hz disc hq i)
    (h.both_size hm hz disc k)).trans ?_)
  rw [←add_mul]
  refine (mul_le_mul_of_nonneg_right (column_cap hu hM z.re) hn).trans ?_
  have hh := mul_le_mul_of_nonneg_left (h.modulus hm hz disc).le
    (mul_pos hp (Real.exp_pos (0.004*|z.re-u|))).le
  linarith only [hh]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractColumn
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V11 V13.FixedPath Phase.Ellipse
set_option maxRecDepth 26000
set_option maxHeartbeats 12500000
set_option Elab.async false
variable {m : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a u l M : ℝ} {z h : ℂ}
    {Q : Fin (m+1) → ℝ}

def product (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (disc : Bool)
    (k : Fin m) (Q : Fin (m+1) → ℝ) (l : ℝ) (i : Fin (m+1)) (q : Bool) (u : ℝ) (z : ℂ) :=
  testFactor q (mean p C a r z disc) z u * complexPhi (z-u) * relative p C a r z disc k Q l i

def gradient (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (disc : Bool)
    (u : ℝ) (z : ℂ) :=
  endpointFactor (mean p C a r z disc) z u * complexPhi (z-u)

theorem density_bound (hz : |z.im| ≤ 0.083) (u : ℝ) :
    ‖complexPhi (z-u)‖ ≤ Real.exp 0.004*gauss (z.re-u) := by
  have he := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at he
  rw [exact_envelope,Complex.sub_re,Complex.sub_im,Complex.ofReal_im,Complex.ofReal_re,
    sub_zero,mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [he])) (bell_positive _).le

theorem Frame.strip (g : Frame p C r a) (hm : m ≤ 12) (disc : Bool) (k : Fin m)
    (hq : ∀ i, |Q i| ≤ 1.1) (hl : 0 < l) (hM : 1.7e6 ≤ M*l) (i : Fin (m+1))
    (q : Bool) (hu : |u| ≤ 45.4) :
    Motion.Logistic.Strip (product p C a r disc k Q l i q u) M u := by
  have hp : 0 < M := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hM) hl.le
  refine ⟨hp,hu,?_,?_⟩
  · intro z hz
    exact ((analytic_testFactor (g.analytic_mean hm hz.le disc) u q).mul
      (Phase.Ellipse.analytic_phi u)).mul (g.relative_analytic hm hz.le disc k Q hl i)
  intro z hz
  rw [product,norm_mul,norm_mul]
  have hf := factors (g.mean_bound hm hz.le disc).le hz.le hu q
  exact (mul_le_mul (mul_le_mul hf (density_bound hz.le u) (norm_nonneg _) (by positivity))
    (g.relative_size hm hz.le disc k hq hl hM i hu) (norm_nonneg _)
    (by have := bell_positive (z.re-u);positivity)).trans_eq (by ring)

theorem endpoint (hh : ‖h‖ ≤ 198) (hz : |z.im| ≤ 0.083) (hu : |u| ≤ 45.4) :
    ‖endpointFactor h z u‖ ≤ 256*(1+|z.re-u|)*1000 := by
  obtain ⟨he,hd,_⟩ := differences hh hz hu
  rw [endpointFactor,norm_mul]
  refine (mul_le_mul he (norm_add_le _ _) (norm_nonneg _) (by norm_num)).trans ?_
  rw [norm_one,norm_div,norm_mul,Complex.norm_ofNat]
  linarith only [mul_le_mul he hd (norm_nonneg _) (by norm_num),abs_nonneg (z.re-u)]

theorem Frame.gradient_strip (g : Frame p C r a) (hm : m ≤ 12) (disc : Bool)
    (hM : 1000 ≤ M) (hu : |u| ≤ 45.4) :
    Motion.Logistic.Strip (gradient p C a r disc u) M u := by
  refine ⟨lt_of_lt_of_le (by norm_num) hM,hu,?_,?_⟩
  · intro z hz
    exact (analytic_endpointFactor (g.analytic_mean hm hz.le disc) u).mul
      (Phase.Ellipse.analytic_phi u)
  intro z hz
  rw [gradient,norm_mul]
  have hf := endpoint (g.mean_bound hm hz.le disc).le hz.le hu
  have hd := mul_le_mul hf (density_bound hz.le u) (norm_nonneg _) (by positivity)
  have hp := bell_positive (z.re-u)
  refine hd.trans ?_
  have he : 1000 ≤ M*Real.exp (0.004*|z.re-u|) :=
    hM.trans (le_mul_of_one_le_right (le_trans (by norm_num) hM)
      (Real.one_le_exp_iff.mpr (by positivity)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  exact le_of_eq (by ring)

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractRepresentation
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow V11 V13.FixedPath Phase.Ellipse
set_option maxRecDepth 26000
set_option maxHeartbeats 12500000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a : ℝ}
    {sel : Fin n → Fin m} {A : Fin (m+1) → Fin n → ℝ} {l : Fin n → ℝ}

theorem Frame.relative_real (h : Frame p C r a) (hj : Joined C)
    (sel : Fin n → Fin m) (A : Fin (m+1) → Fin n → ℝ)
    (l : Fin n → ℝ) (j : Fin n) (i : Fin (m+1)) (y : ℝ) :
    relative p C a r y false (sel j) (fun k => A k j) (l j) i =
      (rel C (dens p) a (column sel A l j) i (y+r):ℂ) := by
  let w := column sel A l j
  let D := fun k => ∫ x in left (C k) a..right (C k) a,
    V13.Flow.D (postAt C (dens p) a (y+r)) (y+r) (val (C k) a x)*dens p x
  let E := fun k : Fin m => dens p (left (C k.succ) a) *
    jumpE C (y+r) (postAt C (dens p) a (y+r)) a k
  have h₁ : (∑ k, (w.1 k - w.1 i)*D k) = (∑ k, (A k j-A i j)*D k)/l j := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (A k j/l j - A i j/l j)*D k = _
    rw [←sub_div,div_mul_eq_mul_div]
  have h₂ : (∑ k : Fin m, w.2 k*dens p (left (C k.succ) a)*
      jumpE C (y+r) (postAt C (dens p) a (y+r)) a k) = E (sel j)/l j := by
    rw [Finset.sum_eq_single_of_mem (sel j) (Finset.mem_univ _)]
    · simp only [w,column,E,if_pos rfl,if_true]
      ring
    intro k _ hk
    simp only [w,column,if_neg (Ne.symm hk),zero_mul]
  have hr : rel C (dens p) a w i (y+r) =
      ((∑ k, (A k j-A i j)*D k)+E (sel j))/V13.Flow.total C (dens p) (y+r) 0 a/l j := by
    rw [rel_eq,h₁,h₂,←add_div]
    ring
  rw [relative,hr,h.den_real,h.both_real hj]
  simp only [h.bulk_real,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_sum,
    Complex.ofReal_mul,D,E]

def observationIntegrand (p : Parameters) (C : Fin (m+1) → Cell) (a : ℝ) (w : Direction m)
    (i : Fin (m+1)) (q : Bool) (u y : ℝ) :=
  (if q then V13.Flow.D (postAt C (dens p) a y) y u else
    V13.Flow.E (postAt C (dens p) a y) y u)*rel C (dens p) a w i y

def gradientIntegrand (p : Parameters) (C : Fin (m+1) → Cell) (a u y : ℝ) :=
  let e := u-postAt C (dens p) a y
  e*(1+e*(y-u)/2)*gauss (y-u)

theorem Frame.product_real (h : Frame p C r a) (hj : Joined C)
    (sel : Fin n → Fin m) (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ)
    (j : Fin n) (i : Fin (m+1)) (q : Bool) (u y : ℝ) :
    product p C a r false (sel j) (fun k => A k j) (l j) i q (u-r) y =
      (observationIntegrand p C a (column sel A l j) i q u (y+r):ℂ) := by
  rw [product,h.relative_real hj,h.mean_real,←Complex.ofReal_sub y,sub_sub_eq_add_sub,real_phi]
  cases q <;> simp only [testFactor,observationIntegrand,Bool.false_eq_true,if_false,if_true,
    V13.Flow.D,V13.Flow.E] <;> push_cast <;> ring

theorem Frame.gradient_real (h : Frame p C r a) (u y : ℝ) :
    gradient p C a r false (u-r) y = (gradientIntegrand p C a u (y+r):ℂ) := by
  rw [gradient,h.mean_real,←Complex.ofReal_sub y,sub_sub_eq_add_sub,real_phi,
    endpointFactor,gradientIntegrand]
  push_cast
  ring

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractActualRule
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse.Motion.Logistic
set_option maxRecDepth 32000
set_option maxHeartbeats 15500000
set_option Elab.async false
variable {m n d : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ : ℝ}
    {sel : Fin n → Fin m} {A : Fin (m+1) → Fin n → ℝ} {l : Fin n → ℝ}
    {b : Fin d → ℝ} {e : Fin (d+1) → ℝ}

def Accurate (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (r : ℝ) (H : ℕ) (f : ℝ → ℝ) :=
  |observation (sample b e (fun y => f (y+r))) H - ∫ y, f y| < 2e-8

def Tests (p : Parameters) (C : Fin (m+1) → Cell) (a r : ℝ) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ)
    (b : Fin d → ℝ) (e : Fin (d+1) → ℝ) (H : ℕ) :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ i, ∀ x ∈ Icc (left (C i) t) (right (C i) t),
    Accurate b e r H (gradientIntegrand p C a (val (C i) a x)) ∧
    ∀ (j : Fin n) (q : Bool), Accurate b e r H
      (observationIntegrand p C a (column sel A l j) i q (val (C i) a x))

variable [NeZero d]

theorem fast {F : ℂ → ℂ} {u : ℝ} {f : ℝ → ℝ} (g : Phase.Ellipse.Motion.Logistic.Admissible b e)
    (h : Strip F 3e12 u) (hf : ∀ y : ℝ, F y = (f (y+r):ℂ)) :
    Accurate b e r 125 f := by
  have he := h.fast g (f:=fun y => f (y+r)) hf
  rw [integral_add_right_eq_self] at he
  exact he

theorem fine {F : ℂ → ℂ} {u : ℝ} {f : ℝ → ℝ} (g : Phase.Ellipse.Motion.Logistic.Admissible b e)
    (h : Strip F 1e14 u) (hf : ∀ y : ℝ, F y = (f (y+r):ℂ)) :
    Accurate b e r 140 f := by
  have he := h.fine g (f:=fun y => f (y+r)) hf
  rw [integral_add_right_eq_self] at he
  exact he

omit [NeZero d] in
theorem Frame.tests (h : Frame p C r a) (hm : m ≤ 12) (hj : V13.Flow.Joined C)
    (g : Phase.Ellipse.Motion.Logistic.Admissible b e) {M : ℝ} {H : ℕ} (hM : 1000 ≤ M)
    (hA : ∀ i j, |A i j| ≤ 1.1) (hl : ∀ j, 0 < l j)
    (hC : ∀ j, 1.7e6 ≤ M*l j)
    (rule : ∀ {F : ℂ → ℂ} {u : ℝ} {f : ℝ → ℝ}, Phase.Ellipse.Motion.Logistic.Admissible b e → Strip F M u →
      (∀ y : ℝ, F y = (f (y+r):ℂ)) → Accurate b e r H f) :
    Tests p C a r sel A l b e H := by
  intro t ht i x hx
  have hu : |val (C i) a x-r| ≤ 45.4 := (h.bounds.support i t ht x hx a h.time).1.le
  refine ⟨rule g (h.gradient_strip hm false hM hu) (h.gradient_real _),?_⟩
  intro j q
  exact rule g (h.strip hm false (sel j) (Q:=fun k => A k j)
    (fun k => hA k j) (hl j) (hC j) i q hu) (h.product_real hj sel A l j i q _)

theorem actual12 (hp : p.σ = 5) (hl : 0 ≤ θ) (hr : θ ≤ 3.355) (k : Fin 32)
    {w : Fin 8 → ℝ} (hv : Short w) (ha : a ∈ Icc (0:ℝ) 1) (g : Phase.Ellipse.Motion.Logistic.Admissible b e) :
    Tests p (shortTrial k θ w) a θ shortSel (qentry (MovingPanels.twelve k))
      (arcLambda k) b e 125 := by
  exact (frame12 hp hl hr k hv ha).tests (by decide) (short_grid hl hr k hv.cap).join g
    (M:=3e12) (by norm_num) (coeff12 k)
    (fun j => lt_of_lt_of_le (by norm_num) (sharp12 k j))
    (fun j => by linarith only [sharp12 k j]) fast

theorem actualWide (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.12) (k : Fin 4)
    {w : Fin 11 → ℝ} (hv : Long w) (ha : a ∈ Icc (0:ℝ) 1) (g : Phase.Ellipse.Motion.Logistic.Admissible b e) :
    Tests p (wideTrial θ w) a (θ-phase) longSel (qentry (MovingPanels.thirteen k))
      (wideLambda k) b e 140 := by
  exact (frameWide hp hθ hv ha).tests (by decide) (wide_grid hθ hv.cap).join g
    (M:=1e14) (by norm_num) (coeffWide k)
    (fun j => lt_of_lt_of_le (by norm_num) (sharpWide k j))
    (fun j => by linarith only [sharpWide k j]) fine

theorem actualLocal (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.002)
    {w : Fin 11 → ℝ} (hv : Long w) (ha : a ∈ Icc (0:ℝ) 1) (g : Phase.Ellipse.Motion.Logistic.Admissible b e) :
    Tests p (localTrial θ w) a (θ-phase) longSel (qentry MovingPanels.panel_local_0)
      Common.lam b e 140 := by
  exact (frameLocal hp hθ hv ha).tests (by decide) (local_grid hθ hv.cap).join g
    (M:=1e14) (by norm_num) coeffLocal
    (fun j => lt_of_lt_of_le (by norm_num) (sharpLocal j))
    (fun j => by linarith only [sharpLocal j]) fine

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractComplex
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 15500000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}

variable {d : Fin (m+2) → ℝ} {P : Fin (m+1) → Outer.Polynomial} {s : ℝ} {b : Axis}

theorem complexSpread {z : ℂ} {Q : Outer.Polynomial}
    (hd : 0 < b.d) (ha : 1 ≤ b.value) (ht : |s| ≤ b.value)
    (hz : ‖z‖ ≤ 3.5) (h : Poly.tested b Q = true) :
    ‖Poly.eval z s 0 Q - (Outer.center Q s:ℂ)‖ < 1.81 := by
  simp only [Poly.tested,decide_eq_true_eq] at h
  obtain ⟨_,hc,hn,_,h₂⟩ := h
  have hp : 0 < b.scale*scale := by unfold Axis.scale scale; positivity
  have he : Poly.eval z s 0 Q = (Outer.center Q s:ℂ) + Poly.eval z s 1 Q.tail := by
    cases Q <;> simp [Poly.eval,Outer.center,evaluate,Phase.Ellipse.T]
  rw [he,add_sub_cancel_left]
  apply lt_of_le_of_lt (Poly.sum_bound hd ha ht hz hc (by omega : Q.tail.length+1 ≤ 11))
  rw [div_lt_iff₀ (by positivity)]
  have hu := (Nat.cast_lt (α:=ℝ)).mpr h₂
  norm_num only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hu ⊢
  linarith only [hu]

def Graph (c : Cell) (a r : ℝ) := ∃ (j : ℝ) (U : ℂ → ℂ),
  |j| ≤ 45.15 ∧ Differentiable ℂ U ∧
  (∀ x : ℝ, U x = (RealCell c r a (mapped (left c a) (right c a) x):ℂ)) ∧
  (∀ x ∈ Icc (left c a) (right c a), |RealCell c r a x-j| ≤ 0.23) ∧
  (∀ t, ‖U (jouk (circle56 t)) - (j:ℂ)‖ ≤ 1.81)

theorem Centers.graph (h : Centers d P s r) (e : Envelope C) (ha : a ∈ Icc (0:ℝ) 1)
    (hd : 0 < b.d) (hb : 1 ≤ b.value) (hs : |s| ≤ b.value)
    (hc : ∀ i, Poly.tested b (P i) = true)
    (he : ∀ i x, (C i).u x = Outer.trial (P i) s (coordinate (C i) x))
    (i : Fin (m+1)) : Graph (C i) a r := by
  let c := C i
  let Z := fun z => Phase.Ellipse.back c.l c.r (Phase.Ellipse.affine (left c a) (right c a) z)
  let U := fun z => Poly.eval (Z z) s 0 (P i) + ((a*c.q:ℝ):ℂ) - (r:ℂ)
  refine ⟨Outer.center (P i) s-r+a*(C i).q,U,?_,?_,?_,?_,?_⟩
  · exact (abs_add_le _ _).trans ((add_le_add (h.translated i).le
      (e.travel ha i)).trans (by norm_num))
  · have hz : Differentiable ℂ Z := by
      unfold Z Phase.Ellipse.back Phase.Ellipse.affine
      simp only [div_eq_mul_inv]
      fun_prop
    exact (((Poly.diff s 0 (P i)).comp hz).add (differentiable_const _)).sub
      (differentiable_const _)
  · intro x
    have hz : Z x = ((coordinate c (mapped (left c a) (right c a) x):ℝ):ℂ) := by
      unfold Z coordinate mapped span Phase.Ellipse.back Phase.Ellipse.affine
      push_cast
      ring
    unfold U
    rw [hz,Poly.exact_real,RealCell,val,he,Complex.ofReal_sub,Complex.ofReal_add]
    rfl
  · intro x hx
    rw [RealCell,val,show (C i).u x + a*(C i).q-r-(Outer.center (P i) s-r+a*(C i).q) =
      (C i).u x-Outer.center (P i) s by ring,he]
    exact (h.spread i _ (argument e ha hx)).le
  intro t
  have hz : ‖Z (jouk (circle56 t))‖ ≤ 3.5 := by
    obtain ⟨_,hl,hu,hw⟩ := e.width i
    rcases hl with h | ⟨h,vl,vr⟩
    · exact (Motion.back_radius h (Trial.motion hu ha) (Trial.motion hw ha) t).le
    unfold Z c left right cut
    rw [vl,vr,mul_zero,add_zero,add_zero]
    exact (Motion.back_fixed h t).le
  have hu := complexSpread hd hb hs hz (hc i)
  rw [show U (jouk (circle56 t)) - ((Outer.center (P i) s-r+a*(C i).q:ℝ):ℂ) =
    Poly.eval (Z (jouk (circle56 t))) s 0 (P i) - (Outer.center (P i) s:ℂ) by
      unfold U c;push_cast;ring]
  exact hu.le

theorem graph12 (hl : 0 ≤ θ) (hr : θ ≤ 3.355) (k : Fin 32)
    {w : Fin 8 → ℝ} (hv : Short w) (ha : a ∈ Icc (0:ℝ) 1) (i : Fin 12) :
    Graph (shortTrial k θ w i) a θ := by
  have ht : |Arc.argument θ| ≤ phaseA.value := phase_ellipse hl (by linarith only [hr])
  have h := centers (b:=phaseA) (q:=10454) (by decide) (by norm_num [phaseA,Axis.value]) ht
    (ht.trans (by norm_num [phaseA,Axis.value])) arc
  rw [shift12] at h
  exact h.graph (sharpEnvelope12 hl hr k hv) ha (by decide) (by norm_num [phaseA,Axis.value])
    ht Poly.arc (fun _ _ => rfl) i

theorem graphWide (hθ : |θ-phase| ≤ 0.12) {w : Fin 11 → ℝ} (hv : Long w)
    (ha : a ∈ Icc (0:ℝ) 1) (i : Fin 13) : Graph (wideTrial θ w i) a (θ-phase) := by
  have ht : |Wide13.argument θ| ≤ 0.75 := by
    change |(θ-phase)/0.16| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.16),div_le_iff₀ (by norm_num)]
    linarith only [hθ]
  have h := centers (b:=phaseB) (q:=7500) (by decide) (by norm_num [phaseB,Axis.value])
    (ht.trans (by norm_num [phaseB,Axis.value])) (ht.trans (by norm_num)) broad
  rw [shiftWide] at h
  exact h.graph (b:=phaseB) (sharpEnvelopeWide hθ hv) ha (by decide) (by norm_num [phaseB,Axis.value])
    (ht.trans (by norm_num [phaseB,Axis.value])) Poly.wide (fun _ _ => rfl) i

theorem graphLocal (hθ : |θ-phase| ≤ 0.002) {w : Fin 11 → ℝ} (hv : Long w)
    (ha : a ∈ Icc (0:ℝ) 1) (i : Fin 13) : Graph (localTrial θ w i) a (θ-phase) := by
  have ht := small_argument (hθ.trans (by norm_num))
  have h := centers (b:=phaseB) (q:=7500) (by decide) (by norm_num [phaseB,Axis.value])
    (ht.trans (by norm_num [phaseB,Axis.value])) (ht.trans (by norm_num)) central
  rw [shiftLocal] at h
  exact h.graph (b:=phaseB) (sharpEnvelopeLocal hθ hv) ha (by decide) (by norm_num [phaseB,Axis.value])
    (ht.trans (by norm_num [phaseB,Axis.value])) Poly.central (fun _ _ => rfl) i

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractNear
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Near
open Parameters V13.FixedPath V11 V13.Flow
set_option maxRecDepth 23000
set_option maxHeartbeats 6000000
set_option Elab.async false
variable {a b c x y u A J : ℝ} {Z U : ℂ}

theorem cell_peak (hab : a ≤ b) :
    ∃ c ∈ Icc a b, (∀ x ∈ Icc a b, |c| ≤ |x|) ∧
    ∀ x ∈ Icc (a-12.5) (b+12.5), |c| ≤ |x|+12.5 := by
  rcases le_or_gt 0 a with ha|ha
  · refine ⟨a,⟨le_rfl,hab⟩,?_,?_⟩
    · intro x hx
      rw [abs_of_nonneg ha]
      exact hx.1.trans (le_abs_self _)
    intro x hx
    rw [abs_of_nonneg ha]
    linarith only [hx.1,le_abs_self x]
  rcases le_or_gt b 0 with hb|hb
  · refine ⟨b,⟨hab,le_rfl⟩,?_,?_⟩
    · intro x hx
      rw [abs_of_nonpos hb]
      linarith only [hx.2,neg_le_abs x]
    intro x hx
    rw [abs_of_nonpos hb]
    linarith only [hx.2,neg_le_abs x]
  refine ⟨0,⟨ha.le,hb.le⟩,fun _ _ => by simp,fun x _ => ?_⟩
  rw [abs_zero]
  positivity

theorem slice (ha : -50 ≤ a) (hb : b ≤ 50) (hab : 0.1 ≤ b-a) :
    ∃ c ∈ Icc a b, (∀ x ∈ Icc a b, sourcePdf x ≤ sourcePdf c) ∧
      (∀ x ∈ Icc (a-12.5) (b+12.5), |c| ≤ |x|+12.5) ∧
      ∃ l, a ≤ l ∧ l+0.1 ≤ b ∧ ∀ x ∈ Icc l (l+0.1), 0.8*sourcePdf c < sourcePdf x := by
  obtain ⟨c,hc,h₁,h₂⟩ := cell_peak (by linarith only [hab] : a ≤ b)
  obtain ⟨l,hl,hr,hd⟩ := peak_slice hab hc
  refine ⟨c,hc,fun x hx => peak_max (h₁ x hx),h₂,l,hl,hr,?_⟩
  intro x hx
  exact peak_floor (abs_le.mpr ⟨ha.trans hc.1,hc.2.trans hb⟩)
    (abs_le.mpr ⟨ha.trans (hl.trans hx.1),hx.2.trans (hr.trans hb)⟩) (hd x hx)

def sourceInflation : ℝ := 50*12.5/25+17.8^2/50
def likelihoodInflation : ℝ := (1.81+0.23)*29+(0.23^2+1.81^2)/2

theorem source_compare (hc : |c| ≤ 50) (hx : |c| ≤ |Z.re|+12.5) (hy : |Z.im| ≤ 17.8) :
    sourceEnvelope Z ≤ Real.exp sourceInflation * sourcePdf c := by
  have hd : c^2-Z.re^2 ≤ 2*50*12.5 := by
    rcases le_or_gt |c| |Z.re| with h|h
    · linarith only [sq_le_sq.mpr h]
    have hh := mul_le_mul (show |c|-|Z.re| ≤ 12.5 by linarith only [hx])
      (show |c|+|Z.re| ≤ 100 by linarith only [hc,h]) (by positivity) (by norm_num)
    rw [sub_mul, mul_add, mul_add] at hh
    nlinarith only [hh,sq_abs c,sq_abs Z.re]
  have hh : Z.im^2 ≤ 17.8^2 := by
    exact sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0:ℝ) < 17.8)];exact hy)
  rw [sourceEnvelope,sourcePdf,sourceShape,mul_left_comm (Real.exp _),← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (div_nonneg norm_pos.le (by norm_num))
  unfold sourceInflation
  linarith only [hd,hh]

theorem signal_compare (ha : |y-a| ≤ 29) (hu : |u-a| ≤ 0.23) (hz : ‖U-(a:ℂ)‖ ≤ 1.81) :
    kernelEnvelope y U ≤ Real.exp likelihoodInflation * gauss (y-u) := by
  have hr : |U.re-a| ≤ 1.81 := by
    simpa only [Complex.sub_re,Complex.ofReal_re] using
      (Complex.abs_re_le_norm _).trans hz
  have hi : |U.im| ≤ 1.81 := by
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using
      (Complex.abs_im_le_norm _).trans hz
  have hm : (U.re-u)*(y-a) ≤ (1.81+0.23)*29 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul ((abs_sub_le U.re a u).trans
      (add_le_add hr (by rwa [abs_sub_comm]))) ha (abs_nonneg _) (by norm_num)
  have h₁ : U.im^2 ≤ 1.81^2 := sq_le_sq.mpr
    (by rw [abs_of_pos (by norm_num : (0:ℝ)<1.81)];exact hi)
  have h₂ : (u-a)^2 ≤ 0.23^2 := sq_le_sq.mpr
    (by rw [abs_of_pos (by norm_num : (0:ℝ)<0.23)];exact hu)
  rw [kernelEnvelope,gauss,gauss,mul_assoc,mul_left_comm (Real.exp likelihoodInflation),
    ←Real.exp_add,←Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) norm_pos.le
  unfold likelihoodInflation
  linarith only [hm,h₁,h₂,sq_nonneg (U.re-a)]

theorem combined_inflation :
    6.55 * Real.exp sourceInflation * Real.exp likelihoodInflation <
      0.04 * Real.exp 100 := by
  have he : 6.55 < 0.04*Real.exp 6 := by
    have hh : (2.7:ℝ)^6 ≤ Real.exp 6 := by
      rw [show (6:ℝ) = (6:ℕ)*1 by norm_num,Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 6
    linarith only [hh]
  rw [mul_assoc,←Real.exp_add]
  refine (mul_lt_mul_of_pos_right he (Real.exp_pos _)).trans_le ?_
  rw [mul_assoc,←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by norm_num [sourceInflation,likelihoodInflation])) (by norm_num)

theorem scaled_kernel (hJ : J ≤ 6.55) (hc : |c| ≤ 50)
    (hx : |c| ≤ |Z.re|+12.5) (hy : |Z.im| ≤ 17.8) (ha : |y-A| ≤ 29)
    (hu : |u-A| ≤ 0.23) (hz : ‖U-(A:ℂ)‖ ≤ 1.81)
    (hs : 0.8*sourcePdf c < sourcePdf x) :
    J*sourceEnvelope Z*kernelEnvelope y U ≤
      0.05*Real.exp 100 * (sourcePdf x * gauss (y-u)) := by
  have hp (d) : 0 < gauss d := mul_pos norm_pos (Real.exp_pos _)
  have he : 0 < sourceEnvelope Z := mul_pos (div_pos norm_pos (by norm_num)) (Real.exp_pos _)
  have hk : 0 < kernelEnvelope y U := mul_pos (hp _) (Real.exp_pos _)
  calc
    _ ≤ 6.55*(Real.exp sourceInflation*sourcePdf c)*
        (Real.exp likelihoodInflation*gauss (y-u)) := by
      exact mul_le_mul (mul_le_mul hJ (source_compare hc hx hy) he.le (by norm_num))
        (signal_compare ha hu hz) hk.le
        (mul_nonneg (by norm_num) (mul_pos (Real.exp_pos _) (sourcePdf_pos c)).le)
    _ = (6.55*Real.exp sourceInflation*Real.exp likelihoodInflation) *
        (sourcePdf c * gauss (y-u)) := by ring
    _ ≤ (0.04*Real.exp 100)*(sourcePdf c * gauss (y-u)) :=
      mul_le_mul_of_nonneg_right combined_inflation.le
        (mul_pos (sourcePdf_pos c) (hp _)).le
    _ = 0.05*Real.exp 100*((0.8*sourcePdf c)*gauss (y-u)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hs.le (hp _).le) (by positivity)

theorem from_slice {f : ℝ → ℝ} {l M : ℝ} (hM : 0 < M)
    (hf : Continuous f) (hp : ∀ x, 0 ≤ f x)
    (ha : a ≤ l) (hb : l+0.1 ≤ b)
    (hs : ∀ x ∈ Icc l (l+0.1), M ≤ 0.05*Real.exp 100*f x) :
    M < Real.exp 100 * ∫ x in a..b, f x := by
  have hl : l ≤ l+0.1 := by linarith
  have h₁ := intervalIntegral.integral_mono_on (μ:=volume) hl
    (f:=fun _ => M) (g:=fun x => 0.05*Real.exp 100*f x)
    (continuous_const.intervalIntegrable _ _) ((continuous_const.mul hf).intervalIntegrable _ _) hs
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at h₁
  have h₂ := intervalIntegral.integral_mono_interval ha hl hb
    (show 0 ≤ᵐ[volume.restrict (Ioc a b)] f from Filter.Eventually.of_forall hp)
    (hf.intervalIntegrable _ _)
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (Real.exp_pos 100).le,hM]

theorem integrated_compare
    {p : ℝ → ℝ} (hp : Continuous p) (ha : -50 ≤ a) (hb : b ≤ 50)
    (hl : 0.1 ≤ b-a) (hJ : (b-a)/2 ≤ 6.55)
    (hr : Z.re ∈ Icc (a-12.5) (b+12.5)) (hi : |Z.im| ≤ 17.8)
    (hy : |y-A| ≤ 29) (hz : ‖U-(A:ℂ)‖ ≤ 1.81)
    (hu : ∀ x ∈ Icc a b, |p x-A| ≤ 0.23) :
    (b-a)/2 * sourceEnvelope Z * kernelEnvelope y U <
      Real.exp 100 * ∫ x in a..b, sourcePdf x*gauss (y-p x) := by
  obtain ⟨c,hc,_,hr',l,h₁,h₂,h₃⟩ := slice ha hb hl
  have hg (d) : 0 < gauss d := mul_pos norm_pos (Real.exp_pos _)
  have hj : 0 < (b-a)/2 := by linarith only [hl]
  have hm : 0 < (b-a)/2 * sourceEnvelope Z * kernelEnvelope y U :=
    mul_pos (mul_pos hj (mul_pos (div_pos norm_pos (by norm_num)) (Real.exp_pos _)))
      (mul_pos (hg _) (Real.exp_pos _))
  refine from_slice hm (f:=fun x => sourcePdf x*gauss (y-p x)) ?_
    (fun x => (mul_pos (sourcePdf_pos x) (hg _)).le) h₁ h₂ ?_
  · unfold sourcePdf sourceShape gauss
    fun_prop
  intro x hx
  exact scaled_kernel hJ (abs_le.mpr ⟨ha.trans hc.1,hc.2.trans hb⟩)
    (hr' _ hr) hi hy (hu _ ⟨h₁.trans hx.1,hx.2.trans h₂⟩) hz (h₃ _ hx)

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Near

end
end

-- V14NewGramAbstractCells
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 15500000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}

open V11
variable {U : ℂ → ℂ} {j : ℝ} {l b : ℝ}

def analyticWeight (l b y : ℝ) (U : ℂ → ℂ) (z : ℂ) :=
  jac l b z * complexPhi ((y:ℂ) - U z)

theorem analyticWeight_norm (hl : l < b) (y : ℝ) (U : ℂ → ℂ) (z : ℂ) :
    ‖analyticWeight l b y U z‖ =
      (b-l)/2 * sourceEnvelope (Phase.Ellipse.affine l b z) * kernelEnvelope y (U z) := by
  have hp : 0 < span l b := half_pos (sub_pos.mpr hl)
  have hq : 0 < normal := by unfold normal; positivity
  have he : ‖complexPhi ((y:ℂ)-U z)‖ = kernelEnvelope y (U z) := by
    simp only [exact_envelope,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_sub,neg_sq,kernelEnvelope]
  rw [analyticWeight,norm_mul,he,jac,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity),Complex.norm_exp,sourceEnvelope,mul_assoc (span l b)]
  rw [show (50:ℂ)=((50:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,Complex.neg_re,
    pow_two,Complex.mul_re,neg_div]
  simp only [pow_two]
  rfl

theorem analyticWeight_real (hp : p.σ = 5)
    (hw : ∀ x : ℝ, U x = (RealCell c r a (mapped (left c a) (right c a) x):ℂ))
    (y x : ℝ) :
    analyticWeight (left c a) (right c a) y U x =
      (span (left c a) (right c a):ℂ)*kernel p c a r y (mapped (left c a) (right c a) x) := by
  rw [analyticWeight,jac_real hp,hw,kernel,Complex.ofReal_mul]
  ring

theorem analyticWeight_diff (hU : Differentiable ℂ U) (l b y : ℝ) :
    Differentiable ℂ (analyticWeight l b y U) := by
  apply (jac_diff l b).mul
  unfold complexPhi
  fun_prop

theorem Frame.near (h : Frame p C r a) (hy : |y-j| ≤ 29)
    (hu : ∀ x ∈ Icc (left (C i) a) (right (C i) a), |RealCell (C i) r a x-j| ≤ 0.23)
    (t : ℝ) (hz : ‖U (jouk (circle56 t))-(j:ℂ)‖ ≤ 1.81) :
    ‖analyticWeight (left (C i) a) (right (C i) a) y U (jouk (circle56 t))‖ <
      Real.exp 100 * part p (C i) a r y false := by
  have hl := h.ordered i
  have hl' := h.envelope.width_lower h.time i
  have hb := (h.envelope.width.moved h.time i).2
  have hm := (abs_le.mp (h.source i _ ⟨le_rfl,hl.le⟩)).1
  have hn := (abs_le.mp (h.source i _ ⟨hl.le,le_rfl⟩)).2
  have hf : Continuous (RealCell (C i) r a) := by
    have := (C i).hu
    unfold RealCell val
    fun_prop
  obtain ⟨hv,hw,hx⟩ := Motion.affine_bounds hl hb t
  have he : atom p (C i) a r y =
      fun x => sourcePdf x * gauss (y-RealCell (C i) r a x) := by
    funext x
    rw [as_product,dens_eq h.sigma,mul_comm,neg_div]
    rfl
  rw [analyticWeight_norm hl,part,he]
  exact Motion.Near.integrated_compare hf hm hn (by linarith only [hl'])
    (by linarith only [hb]) ⟨hw.le,hx.le⟩ hv.le hy hz hu

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractRotation
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 15500000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}

variable {l b B : ℝ} {K : ℝ → ℂ} {F : ℂ → ℂ}

theorem projection_rule (hl : l < b) (hk : Continuous K) (hf : Differentiable ℂ F)
    (hb : ∀ t, ‖F (jouk (circle56 t))‖ ≤ B) (hB : 0 < B)
    (he : ∀ x : ℝ, F x = (span l b:ℂ)*K (mapped l b x)) {w : ℂ} (hw : ‖w‖ = 1) :
    |(w*(cumulative l b true K - cumulative l b false K)).re| < 3e-71*B := by
  have h₁ : ∀ t, ‖w*F (jouk (circle56 t))‖ ≤ B := by
    intro t
    rw [norm_mul,hw,one_mul]
    exact hb t
  have h' := error56 ((differentiable_const w).fun_mul hf).differentiableOn h₁ hB
  have ha : span l b ≠ 0 := (half_pos (sub_pos.mpr hl)).ne'
  have hl' : span l b*(-1)+(l+b)/2 = l := by unfold span; ring
  have hb' : span l b*1+(l+b)/2 = b := by unfold span; ring
  let f := fun x => (w*K x).re
  have hi : (∫ x in (-1:ℝ)..1, span l b * f (mapped l b x)) = ∫ x in l..b, f x := by
    unfold mapped
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_add f ha,
      hl',hb',smul_eq_mul,mul_inv_cancel_left₀ ha]
  have h₂ (x : ℝ) : (w * F x).re = span l b * f (mapped l b x) := by
    rw [he,mul_left_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have h₃ := h'.1.trans_lt h'.2
  unfold Phase.Ellipse.discrepancy at h₃
  simp only [h₂,hi] at h₃
  rw [mul_sub,Complex.sub_re,←projection hl hk,←projection hl hk]
  exact h₃

theorem complex_rule (hl : l < b) (hk : Continuous K) (hf : Differentiable ℂ F)
    (hb : ∀ t, ‖F (jouk (circle56 t))‖ ≤ B) (hB : 0 < B)
    (he : ∀ x : ℝ, F x = (span l b:ℂ)*K (mapped l b x)) :
    ‖cumulative l b true K - cumulative l b false K‖ < 3e-71*B := by
  let d := cumulative l b true K - cumulative l b false K
  change ‖d‖ < _
  by_cases hd : d = 0
  · rw [hd,norm_zero]
    positivity
  have hw : ‖(‖d‖:ℂ)/d‖ = 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hd)]
  have h := projection_rule hl hk hf hb hB he hw
  change |((‖d‖:ℂ)/d*d).re| < _ at h
  rw [div_mul_cancel₀ _ hd,Complex.ofReal_re,abs_of_nonneg (norm_nonneg _)] at h
  exact h

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractFar
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 15500000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}

open V11
variable {j : ℝ}

theorem Frame.nonnegative (h : Frame p C r a) (i : Fin (m+1)) (y : ℝ) (disc : Bool) :
    0 ≤ part p (C i) a r y disc := by
  cases disc
  · exact h.envelope.positive h.sigma h.time i (y+r)
  exact le_trans (mul_nonneg (by norm_num) (atom_pos ..).le) (h.taken 0 i y)

theorem Frame.far (h : Frame p C r a) (hy : 29 < |y-j|)
    (hu : ∀ x ∈ Icc (left (C i) a) (right (C i) a), |RealCell (C i) r a x-j| ≤ 0.23)
    (disc : Bool) :
    part p (C i) a r y disc ≤ 2 * Real.exp (-(28.77^2/2)) := by
  let f := atom p (C i) a r y
  let E := Real.exp (-(28.77^2/2))
  have he : 0 < E := Real.exp_pos _
  have hf : Continuous f := atom_cont h.sigma _ _ _ _
  have hg (x : ℝ) (hx : x ∈ Icc (left (C i) a) (right (C i) a)) :
      f x ≤ (0.08*E)*1 := by
    have hn : 28.77 ≤ |y-RealCell (C i) r a x| := by
      linarith only [hy,hu x hx,abs_sub_le y (RealCell (C i) r a x) j]
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 28.77) hn 2
    rw [sq_abs] at hh
    have hk : gauss (y-RealCell (C i) r a x) ≤ E := by
      rw [gauss]
      exact (mul_le_of_le_one_left (Real.exp_pos _).le
        (by unfold unitFactor;linarith only [Gap.Lift.normal_high])).trans
          (Real.exp_le_exp.mpr (by linarith only [hh]))
    have hd : dens p x ≤ 0.08 := by
      rw [dens_eq h.sigma]
      exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
        linarith only [sq_nonneg x]))).trans (by linarith only [Gap.Lift.normal_high])
    rw [mul_one]
    unfold f
    rw [as_product,mul_comm]
    exact mul_le_mul hd hk (mul_pos norm_pos (Real.exp_pos _)).le (by norm_num)
  have hm := unit_mass (h.ordered i) (h.envelope.width.moved h.time i).2 disc
  have hw := mono (h.ordered i) hf (continuous_const (y:=(0.08*E)*1)) hg disc
  rw [scalar] at hw
  exact hw.trans ((mul_le_mul_of_nonneg_left hm (by positivity)).trans (by
    change 0.08*E*15 ≤ 2*E;linarith only [he]))

def slack (p : Parameters) (c : Cell) (a r y : ℝ) :=
  3e-71 * Real.exp 100 * part p c a r y false + 4*Real.exp (-(28.77^2/2))

theorem near_coeff : 3e-71 * Real.exp 100 < 9e-28 := by
  have he := pow_le_pow_left₀ (Real.exp_pos 1).le
    (by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 2.719) 100
  rw [←Real.exp_nat_mul,mul_one] at he
  norm_num at he
  linarith only [he]

theorem far_coeff : 52 * Real.exp (-(28.77^2/2)) < 1e-74 * Real.exp (-235) := by
  have he := exp_lower_nat 178
  norm_num at he
  have hs := mul_le_mul_of_nonneg_right he (Real.exp_pos (-(28.77^2/2))).le
  rw [←Real.exp_add] at hs
  have hh := Real.exp_le_exp.mpr (by norm_num : (178:ℝ)+ -(28.77^2/2) ≤ -235)
  linarith only [hs,hh,Real.exp_pos (-(28.77^2/2))]

theorem Frame.slack_total (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45) :
    (∑ i, slack p (C i) a r y) < 1e-27 * evidence p C a r y false := by
  have hn : ((m+1:ℕ):ℝ) ≤ 13 := by exact_mod_cast (show m+1 ≤ 13 by omega)
  have hb := h.outer hy false
  have hh := mul_lt_mul_of_pos_right near_coeff ((Real.exp_pos _).trans hb)
  simp only [slack,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change 3e-71*Real.exp 100*evidence p C a r y false +
    4*(((m+1:ℕ):ℝ)*Real.exp (-(28.77^2/2))) < _
  linarith only [hb,hh,far_coeff,Real.exp_pos (-235),
    mul_le_mul_of_nonneg_right hn (Real.exp_pos (-(28.77^2/2))).le]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end
