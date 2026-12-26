/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP69Nodes

@[expose] public section

-- V14NewGramAbstractTest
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

variable {B : ℝ} {f : ℂ → ℂ}

def test (p : Parameters) (c : Cell) (a r y : ℝ) (disc : Bool) (f : ℂ → ℂ) :=
  moment p c a r y disc (fun x => f (RealCell c r a x))

theorem Frame.test_size (h : Frame p C r a) (hf : Continuous f)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 45.4 → ‖f z‖ ≤ B) (i : Fin (m+1)) (y : ℝ) (disc : Bool) :
    ‖test p (C i) a r y disc f‖ ≤ B*part p (C i) a r y disc := by
  have hu : Continuous (fun x => f (RealCell (C i) r a x)) := by
    have := (C i).hu
    unfold RealCell val
    fun_prop
  have hd : ∀ x ∈ Icc (left (C i) a) (right (C i) a), ‖f (RealCell (C i) r a x)‖ ≤ B := by
    intro x hx
    apply hb
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (h.bounds.support i a h.time x hx a h.time).1.le
  simpa only [inflate,Complex.ofReal_im,Complex.ofReal_re,zero_pow (by decide : 2 ≠ 0),zero_div,
    Real.exp_zero,one_mul] using! h.bound (y:ℂ) disc hu hd

theorem Frame.test_error (h : Frame p C r a) (g : Graph (C i) a r)
    (hf : Differentiable ℂ f) (hb : ∀ z : ℂ, ‖z‖ ≤ 47 → ‖f z‖ ≤ B) (hB : 0 < B)
    (y : ℝ) :
    ‖test p (C i) a r y true f - test p (C i) a r y false f‖ ≤ B*slack p (C i) a r y := by
  obtain ⟨j,U,hj,hU,he,hu,hz⟩ := g
  rcases le_or_gt |y-j| 29 with hy|hy
  · let c := C i
    let l := left c a
    let b := right c a
    let F := fun z => f (U z) * analyticWeight l b y U z
    have hd : Differentiable ℂ F := (hf.comp hU).mul (analyticWeight_diff hU _ _ _)
    have hn (t) := h.near hy hu t (hz t)
    have hp : 0 < Real.exp 100*part p c a r y false := (norm_nonneg _).trans_lt (hn 0)
    have hw (t : ℝ) : ‖F (jouk (circle56 t))‖ ≤ B*(Real.exp 100*part p c a r y false) := by
      have hj' : ‖(j:ℂ)‖ ≤ 45.15 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hj
      have hs : ‖U (jouk (circle56 t))‖ ≤ 47 := by
        have hh := (norm_add_le _ _).trans (add_le_add (hz t) hj')
        rw [sub_add_cancel] at hh
        exact hh.trans (by norm_num)
      unfold F
      rw [norm_mul]
      exact mul_le_mul (hb _ hs) (hn t).le (norm_nonneg _) hB.le
    have hk : Continuous (fun x => f (RealCell c r a x) * kernel p c a r y x) := by
      have := c.hu
      refine Continuous.mul ?_ (kernel_cont h.sigma c a r y)
      unfold RealCell val
      exact hf.continuous.comp (Complex.continuous_ofReal.comp (by fun_prop))
    have ht := complex_rule (h.ordered i) hk hd hw (mul_pos hB hp) (by
      intro x
      unfold F l b
      rw [he,analyticWeight_real h.sigma he,mul_left_comm])
    refine ht.le.trans ?_
    unfold slack c
    linarith only [mul_pos hB (Real.exp_pos (-(28.77^2/2)))]
  have hs (disc : Bool) := (h.test_size hf.continuous
    (fun z hz => hb z (hz.trans (by norm_num))) i y disc).trans
      (mul_le_mul_of_nonneg_left (h.far hy hu disc) hB.le)
  refine (norm_sub_le _ _).trans ((add_le_add (hs true) (hs false)).trans ?_)
  unfold slack
  linarith only [mul_nonneg (mul_pos hB (Real.exp_pos 100)).le (h.nonnegative i y false)]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractTotal
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 600000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}

variable {B : ℝ} {f : ℂ → ℂ}

def Sound (C : Fin (m+1) → Cell) (a r : ℝ) := ∀ i, Graph (C i) a r

theorem Frame.test_total (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hf : Differentiable ℂ f) (hb : ∀ z : ℂ, ‖z‖ ≤ 47 → ‖f z‖ ≤ B) (hB : 0 < B)
    (hy : |y| ≤ 57.45) :
    ‖(∑ i, test p (C i) a r y true f) - (∑ i, test p (C i) a r y false f)‖ <
      B * (1e-27 * evidence p C a r y false) := by
  rw [←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans_lt ?_
  refine (Finset.sum_le_sum fun i _ => h.test_error (g i) hf hb hB y).trans_lt ?_
  rw [←Finset.mul_sum]
  exact mul_lt_mul_of_pos_left (h.slack_total hm hy) hB

theorem Frame.den_cast (h : Frame p C r a) (y : ℝ) (disc : Bool) :
    den p C a r y disc = (evidence p C a r y disc:ℂ) := by
  cases disc
  · exact h.den_real y
  simp only [den,evidence,Kcell,cumulative,part,if_true,kernel_real,Complex.ofReal_sum,
    Complex.ofReal_mul]

theorem Frame.den_size (h : Frame p C r a) (y : ℝ) (disc : Bool) :
    ‖den p C a r y disc‖ = evidence p C a r y disc := by
  rw [h.den_cast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.real_nonneg y disc)]

theorem Frame.den_error (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) :
    ‖den p C a r y true - den p C a r y false‖ < 1e-27 * evidence p C a r y false := by
  have he := h.test_total g hm (differentiable_const (1:ℂ)) (B:=1)
    (fun _ _ => by norm_num) zero_lt_one hy
  simpa only [den,Kcell,test,moment,one_mul] using he

theorem Frame.evidence_error (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) :
    |evidence p C a r y true - evidence p C a r y false| < 1e-27 * evidence p C a r y false := by
  have he := h.den_error g hm hy
  rwa [h.den_cast,h.den_cast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at he

theorem Frame.first_error (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) :
    ‖first p C a r y true - first p C a r y false‖ <
      47 * (1e-27 * evidence p C a r y false) := by
  have hs := h.test_total g hm (f:=id) differentiable_id (B:=47) (fun _ hh => hh) (by norm_num) hy
  simpa only [first,test,id_eq] using hs

theorem Frame.positive_real (h : Frame p C r a) (hy : |y| ≤ 57.45) (disc : Bool) :
    0 < ‖den p C a r y disc‖ := by
  rw [h.den_size]
  exact (Real.exp_pos _).trans (h.outer hy disc)

theorem Frame.precise_mean (h : Frame p C r a) (hy : |y| ≤ 57.45) (disc : Bool) :
    ‖mean p C a r y disc‖ ≤ 45.4 := by
  rw [mean,norm_div,div_le_iff₀ (h.positive_real hy disc),h.den_size,evidence,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  exact h.test_size continuous_id (B:=45.4) (fun _ hh => hh) i y disc

theorem quotient {A B P Q : ℂ} (hp : 0 < ‖P‖) (hq : 0 < ‖Q‖) :
    ‖A/P-B/Q‖*‖Q‖ ≤ ‖A-B‖ + ‖A/P‖ * ‖P-Q‖ := by
  have hp' := norm_ne_zero_iff.mp hp.ne'
  have hq' := norm_ne_zero_iff.mp hq.ne'
  rw [←norm_mul,←norm_mul,show (A/P-B/Q)*Q = A-B-A/P*(P-Q) by
    field_simp;ring]
  exact norm_sub_le _ _

theorem Frame.mean_error (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) :
    ‖mean p C a r y true - mean p C a r y false‖ < 1e-25 := by
  have hh := quotient (A:=first p C a r y true) (B:=first p C a r y false)
    (h.positive_real hy true) (h.positive_real hy false)
  have he := mul_le_mul (h.precise_mean hy true) (h.den_error g hm hy).le
    (norm_nonneg _) (by norm_num)
  rw [h.den_size] at hh
  apply lt_of_mul_lt_mul_right _ ((Real.exp_pos _).trans (h.outer hy false)).le
  unfold mean at *
  linarith only [he,hh,h.first_error g hm hy,(Real.exp_pos _).trans (h.outer hy false)]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractBulkChange
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 900000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}

variable {s t z : ℂ}

theorem factor_le (hy : |y| ≤ 57.45) (hs : ‖s‖ ≤ 45.4) (hz : ‖z‖ ≤ 47) :
    ‖testFactor true s y z‖ ≤ 1e4 := by
  have hy' : ‖(y:ℂ)‖ ≤ 57.45 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hy
  simp only [testFactor,if_true]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_mul]
  refine (add_le_add le_rfl (mul_le_mul ((norm_sub_le _ _).trans (add_le_add hz hs))
    ((norm_sub_le _ _).trans (add_le_add hy' hz)) (norm_nonneg _) (by norm_num))).trans ?_
  norm_num

theorem factor_diff (s : ℂ) (y : ℝ) : Differentiable ℂ (testFactor true s y) := by
  unfold testFactor
  simp only [if_true]
  fun_prop

theorem Frame.shift_factor (h : Frame p C r a) (i : Fin (m+1)) (disc : Bool)
    (y : ℝ) (s t : ℂ) :
    test p (C i) a r y disc (testFactor true s y) -
      test p (C i) a r y disc (testFactor true t y) =
    (t-s)*((y:ℂ)*Kcell p (C i) a r y disc - test p (C i) a r y disc id) := by
  have hu : Continuous (fun x => (RealCell (C i) r a x:ℂ)) := by
    have := (C i).hu
    unfold RealCell val
    fun_prop
  have hk := kernel_cont h.sigma (C i) a r y
  unfold test moment Kcell
  rw [linearity _ _ _ s y hu hk,linearity _ _ _ t y hu hk]
  simp only [id_eq]
  ring

theorem Frame.norm_cell (h : Frame p C r a) (i : Fin (m+1)) (y : ℝ) (disc : Bool) :
    ‖Kcell p (C i) a r y disc‖ ≤ part p (C i) a r y disc := by
  have he := h.test_size (continuous_const (y:=(1:ℂ))) (B:=1)
    (fun _ _ => by norm_num) i y disc
  simpa only [test,moment,one_mul] using! he

theorem Frame.sensitivity (h : Frame p C r a) (i : Fin (m+1)) (disc : Bool)
    (hy : |y| ≤ 57.45) (s t : ℂ) :
    ‖test p (C i) a r y disc (testFactor true s y) -
      test p (C i) a r y disc (testFactor true t y)‖ ≤
    ‖s-t‖ * (104*part p (C i) a r y disc) := by
  rw [h.shift_factor,norm_mul,norm_sub_rev t s]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have he := h.test_size continuous_id (B:=45.4) (fun _ hh => hh) i y disc
  have hh := mul_le_mul hy (h.norm_cell i y disc) (norm_nonneg _) (by norm_num)
  linarith only [hh,he,h.nonnegative i y disc]

theorem Frame.local_slack (h : Frame p C r a) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) (i : Fin (m+1)) :
    slack p (C i) a r y < 1e-27 * evidence p C a r y false := by
  refine lt_of_le_of_lt (Finset.single_le_sum (f:=fun j => slack p (C j) a r y) ?_
    (Finset.mem_univ i)) (h.slack_total hm hy)
  intro j _
  have := h.nonnegative j y false
  unfold slack
  positivity

theorem Frame.bulk_change (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) (i : Fin (m+1)) :
    ‖bulk p C a r y true i - bulk p C a r y false i‖ <
      3e-23 * evidence p C a r y false := by
  let s := mean p C a r y true
  let t := mean p C a r y false
  let M := fun (d : Bool) (z : ℂ) => test p (C i) a r y d (testFactor true z y)
  have hs : ‖s‖ ≤ 45.4 := h.precise_mean hy true
  have he := h.test_error (g i) (factor_diff s y) (fun _ hz => factor_le hy hs hz)
    (by norm_num) y
  have hh : ‖M false s - M false t‖ ≤ 1e-25*(104*evidence p C a r y false) :=
    (h.sensitivity i false hy s t).trans (mul_le_mul (h.mean_error g hm hy).le
      (mul_le_mul_of_nonneg_left (h.single i y false) (by norm_num))
      (mul_nonneg (by norm_num) (h.nonnegative i y false)) (by norm_num))
  change ‖M true s - M false t‖ < _
  rw [←sub_add_sub_cancel (M true s) (M false s) (M false t)]
  refine (norm_add_le _ _).trans_lt ?_
  change ‖M true s - M false s‖ ≤ _ at he
  linarith only [hh,he,h.local_slack hm hy i,(Real.exp_pos _).trans (h.outer hy false)]

theorem Frame.bulk_normalized (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) (i : Fin (m+1)) :
    ‖bulk p C a r y true i/den p C a r y true -
      bulk p C a r y false i/den p C a r y false‖ < 4e-23 := by
  have hs : ‖bulk p C a r y true i/den p C a r y true‖ ≤ 1e4 := by
    rw [norm_div,div_le_iff₀ (h.positive_real hy true),h.den_size]
    exact (h.test_size (factor_diff _ y).continuous
      (fun _ hz => factor_le hy (h.precise_mean hy true) (hz.trans (by norm_num))) i y true).trans
        (mul_le_mul_of_nonneg_left (h.single i y true) (by norm_num))
  have he := mul_le_mul hs (h.den_error g hm hy).le (norm_nonneg _) (by norm_num)
  have hh := quotient (A:=bulk p C a r y true i) (B:=bulk p C a r y false i)
    (h.positive_real hy true) (h.positive_real hy false)
  rw [h.den_size] at hh
  apply lt_of_mul_lt_mul_right _ ((Real.exp_pos _).trans (h.outer hy false)).le
  linarith only [he,hh,h.bulk_change g hm hy i,(Real.exp_pos _).trans (h.outer hy false)]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractSideChange
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 900000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}


theorem damp_moving (hy : |y| ≤ 57.45) : damp y ≤ 2 := by
  have hh := Real.add_one_le_exp (-(0.002*(|y|+50)))
  rw [Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _)] at hh
  unfold damp
  linarith only [hh,mul_le_mul_of_nonneg_right hy (Real.exp_pos (0.002*(|y|+50))).le,
    Real.exp_pos (0.002*(|y|+50))]

theorem Frame.side_mass (h : Frame p C r a) (hy : |y| ≤ 57.45)
    (hx : x = left (C i) a ∨ x = right (C i) a) (disc : Bool) :
    ‖kernel p (C i) a r y x‖ ≤ 1000 * evidence p C a r y disc := by
  rw [kernel_real,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (atom_pos ..)]
  refine (h.sided hx y disc).trans (mul_le_mul_of_nonneg_right ?_ (h.real_nonneg y disc))
  linarith only [damp_moving hy]

theorem Frame.normalized_side (h : Frame p C r a) (hy : |y| ≤ 57.45)
    (hx : x = left (C i) a ∨ x = right (C i) a) (disc : Bool) :
    ‖side p C a r y disc i x / den p C a r y disc‖ ≤ 91000 := by
  have hu : x ∈ Icc (left (C i) a) (right (C i) a) := by
    rcases hx with hx|hx
    · rw [hx]; exact left_mem_Icc.mpr (h.ordered i).le
    rw [hx]; exact right_mem_Icc.mpr (h.ordered i).le
  have he : ‖(RealCell (C i) r a x:ℂ) - mean p C a r y disc‖ ≤ 91 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [(h.bounds.support i a h.time x hu a h.time).1,h.precise_mean hy disc]
  rw [norm_div,div_le_iff₀ (h.positive_real hy disc),h.den_size,side,norm_mul]
  exact (mul_le_mul he (h.side_mass hy hx disc) (norm_nonneg _) (by norm_num)).trans_eq
    (by ring)

theorem Frame.side_change (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) (hx : x = left (C i) a ∨ x = right (C i) a) :
    ‖side p C a r y true i x - side p C a r y false i x‖ ≤
      1e-22 * evidence p C a r y false := by
  rw [side,side,←sub_mul,sub_sub_sub_cancel_left,norm_mul,norm_sub_rev]
  exact (mul_le_mul (h.mean_error g hm hy).le (h.side_mass hy hx false)
    (norm_nonneg _) (by norm_num)).trans_eq (by ring)

theorem Frame.sides_normalized (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) (hx : x = left (C i) a ∨ x = right (C i) a) :
    ‖side p C a r y true i x/den p C a r y true -
      side p C a r y false i x/den p C a r y false‖ < 2e-22 := by
  have he := mul_le_mul (h.normalized_side hy hx true) (h.den_error g hm hy).le
    (norm_nonneg _) (by norm_num)
  have hh := quotient (A:=side p C a r y true i x) (B:=side p C a r y false i x)
    (h.positive_real hy true) (h.positive_real hy false)
  rw [h.den_size] at hh
  apply lt_of_mul_lt_mul_right _ ((Real.exp_pos _).trans (h.outer hy false)).le
  linarith only [he,hh,h.side_change g hm hy hx,(Real.exp_pos _).trans (h.outer hy false)]

theorem Frame.both_normalized (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) (k : Fin m) :
    ‖both p C a r y true k/den p C a r y true -
      both p C a r y false k/den p C a r y false‖ < 4e-22 := by
  rw [both,both,sub_div,sub_div,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans_lt
    ((add_lt_add (h.sides_normalized g hm hy (i:=k.castSucc) (Or.inr rfl))
      (h.sides_normalized g hm hy (i:=k.succ) (Or.inl rfl))).trans_eq (by norm_num))

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractRelativeChange
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 900000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}

variable {Q : Fin (m+1) → ℝ} {l : ℝ}

def scaled (p : Parameters) (C : Fin (m+1) → Cell) (a r y : ℝ)
    (disc : Bool) (Q : Fin (m+1) → ℝ) (i : Fin (m+1)) :=
  ∑ j, ((Q j-Q i:ℝ):ℂ) * (bulk p C a r y disc j / den p C a r y disc)

theorem relative_eq (p : Parameters) (C : Fin (m+1) → Cell) (a r y : ℝ)
    (disc : Bool) (k : Fin m) (Q : Fin (m+1) → ℝ) (l : ℝ) (i : Fin (m+1)) :
    relative p C a r y disc k Q l i =
      (scaled p C a r y disc Q i + both p C a r y disc k / den p C a r y disc) / l := by
  rw [relative,add_div,Finset.sum_div,scaled]
  simp only [mul_div_assoc]

theorem Frame.scaled_change (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) (hq : ∀ i, |Q i| ≤ 1.1) (i : Fin (m+1)) :
    ‖scaled p C a r y true Q i - scaled p C a r y false Q i‖ ≤ 1.15e-21 := by
  have hn : ((m+1:ℕ):ℝ) ≤ 13 := by exact_mod_cast (show m+1 ≤ 13 by omega)
  rw [scaled,scaled,←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g:=fun _ => (2.2:ℝ)*4e-23) ?_).trans ?_
  · intro j _
    rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul ((abs_sub _ _).trans ((add_le_add (hq j) (hq i)).trans (by norm_num)))
      (h.bulk_normalized g hm hy j).le (norm_nonneg _) (by norm_num)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [hn]

theorem Frame.relative_change (h : Frame p C r a) (g : Sound C a r) (hm : m ≤ 12)
    (hy : |y| ≤ 57.45) (k : Fin m) (hq : ∀ i, |Q i| ≤ 1.1)
    (hl : 1.7e-8 ≤ l) (i : Fin (m+1)) :
    ‖relative p C a r y true k Q l i - relative p C a r y false k Q l i‖ < 1e-13 := by
  have hp : 0 < l := lt_of_lt_of_le (by norm_num) hl
  rw [relative_eq,relative_eq,←sub_div,add_sub_add_comm,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hp,div_lt_iff₀ hp]
  refine (norm_add_le _ _).trans_lt ?_
  linarith only [h.scaled_change g hm hy hq i,h.both_normalized g hm hy k,hl]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractDiscard
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1050000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}
open V11
variable {K : Fin (m+1) → Bool} {u : ℝ}


def Distant (C : Fin (m+1) → Cell) (a r y : ℝ) (K : Fin (m+1) → Bool) :=
  ∀ i, K i = false → ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (left (C i) t) (right (C i) t),
    26.3 ≤ |y-RealCell (C i) r a x|

set_option exponentiation.threshold 1000 in
theorem gaussian_drop (h : 26.3 ≤ |y-u|) :
    gauss (y-u) < 5e-48*Real.exp (-235) ∧ gauss (y-u) < 1e-145 := by
  have hn : gauss (y-u) ≤ Real.exp (-(26.3^2/2)) := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 26.3) h 2
    rw [sq_abs] at hh
    rw [gauss]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le
      (by unfold unitFactor;linarith only [Gap.Lift.normal_high])).trans
        (Real.exp_le_exp.mpr (by linarith only [hh]))
  have hq := Real.exp_pos (-(26.3^2/2))
  constructor
  · have he : (1359/500:ℝ)^110 ≤ Real.exp 110 := by
      have hh := exp_lower_nat 110
      norm_num at hh ⊢
      exact hh
    have hc : (2e47:ℝ) < (1359/500:ℝ)^110 := by norm_num
    have hs := mul_lt_mul_of_pos_right (hc.trans_le he) hq
    rw [←Real.exp_add] at hs
    have ht := Real.exp_le_exp.mpr (by norm_num : (110:ℝ)+ -(26.3^2/2) ≤ -235)
    linarith only [hs,ht,hn]
  have he : (1359/500:ℝ)^340 ≤ Real.exp 340 := by
    have hh := exp_lower_nat 340
    norm_num at hh ⊢
    exact hh
  have hc : (1e145:ℝ) < (1359/500:ℝ)^340 := by norm_num
  have hs := mul_lt_mul_of_pos_right (hc.trans_le he) hq
  rw [←Real.exp_add] at hs
  have ht := Real.exp_le_one_iff.mpr (by norm_num : (340:ℝ)+ -(26.3^2/2) ≤ 0)
  linarith only [hs,ht,hn]

theorem Frame.atom_drop (h : Frame p C r a) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) (hi : K i = false)
    (hx : x ∈ Icc (left (C i) a) (right (C i) a)) :
    atom p (C i) a r y x ≤ 4e-49 * evidence p C a r y true := by
  have he := (gaussian_drop (hd i hi a h.time x hx)).1
  have hu : dens p x ≤ 0.08 := by
    rw [dens_eq h.sigma]
    exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
      linarith only [sq_nonneg x]))).trans (by linarith only [Gap.Lift.normal_high])
  rw [as_product]
  refine (mul_le_mul he.le hu (gaussianPDFReal_pos _ _ _ p.Vpos).le (by positivity)).trans ?_
  linarith only [h.outer hy true]

theorem Frame.part_drop (h : Frame p C r a) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) (hi : K i = false) :
    part p (C i) a r y true ≤ 1e-47 * evidence p C a r y true := by
  let E := evidence p C a r y true
  have he : 0 < E := (Real.exp_pos _).trans (h.outer hy true)
  have hm := unit_mass (h.ordered i) (h.envelope.width.moved h.time i).2 true
  have hw := mono (h.ordered i) (atom_cont h.sigma (C i) a r y)
    (continuous_const (y:=(4e-49*E)*1))
    (fun _ hx => by rw [mul_one];exact h.atom_drop hy hd hi hx) true
  rw [scalar] at hw
  exact hw.trans ((mul_le_mul_of_nonneg_left hm (by positivity)).trans (by
    change 4e-49*E*15 ≤ 1e-47*E;linarith only [he]))

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractPartial
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1050000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}
open V11
variable {K : Fin (m+1) → Bool} {u : ℝ}


def mask (b : Bool) (x : ℂ) := if b then x else 0

def trimmed (K : Fin (m+1) → Bool) (f : Fin (m+1) → ℂ) :=
  ∑ i, mask (K i) (f i)

def partialDen (p : Parameters) (C : Fin (m+1) → Cell) (a r y : ℝ)
    (K : Fin (m+1) → Bool) :=
  trimmed K (fun i => Kcell p (C i) a r y true)

def partialFirst (p : Parameters) (C : Fin (m+1) → Cell) (a r y : ℝ)
    (K : Fin (m+1) → Bool) :=
  trimmed K (fun i => test p (C i) a r y true id)

def partialMean (p : Parameters) (C : Fin (m+1) → Cell) (a r y : ℝ)
    (K : Fin (m+1) → Bool) :=
  partialFirst p C a r y K / partialDen p C a r y K

theorem removed {B : ℝ} (hm : m ≤ 12) (hB : 0 ≤ B) (f : Fin (m+1) → ℂ)
    (hf : ∀ i, K i = false → ‖f i‖ ≤ B) :
    ‖(∑ i, f i) - trimmed K f‖ ≤ 13 * B := by
  have hn : ((m+1:ℕ):ℝ) ≤ 13 := by exact_mod_cast (show m+1 ≤ 13 by omega)
  rw [trimmed,←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g:=fun _ => B) ?_).trans ?_
  · intro i _
    cases hi : K i with
    | true => simpa only [mask,if_true,sub_self,norm_zero] using hB
    | false => simpa only [mask,Bool.false_eq_true,if_false,sub_zero] using hf i hi
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hn hB

theorem Frame.partial_den (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) :
    ‖den p C a r y true - partialDen p C a r y K‖ ≤ 1e-45 * evidence p C a r y true := by
  have hp := h.real_nonneg y true
  rw [den,partialDen]
  refine (removed hm (B:=1e-47 * evidence p C a r y true) (by positivity) _ ?_).trans ?_
  · intro i hi
    exact (h.norm_cell i y true).trans (h.part_drop hy hd hi)
  linarith only [hp]

theorem Frame.partial_lower (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) :
    0.99 * evidence p C a r y true ≤ ‖partialDen p C a r y K‖ := by
  have he := (norm_sub_norm_le (den p C a r y true) _).trans (h.partial_den hm hy hd)
  rw [h.den_size] at he
  linarith only [he,h.real_nonneg y true]

theorem Frame.partial_pos (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) :
    0 < ‖partialDen p C a r y K‖ :=
  lt_of_lt_of_le (mul_pos (by norm_num) ((Real.exp_pos _).trans (h.outer hy true)))
    (h.partial_lower hm hy hd)

theorem Frame.partial_first (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) :
    ‖first p C a r y true - partialFirst p C a r y K‖ ≤ 1e-44 * evidence p C a r y true := by
  have hp := h.real_nonneg y true
  have hh := removed (K:=K) hm (B:=45.4*(1e-47 * evidence p C a r y true)) (by positivity)
    (fun i => test p (C i) a r y true id) (fun i hi =>
      (h.test_size continuous_id (B:=45.4) (fun _ hu => hu) i y true).trans
        (mul_le_mul_of_nonneg_left (h.part_drop hy hd hi) (by norm_num)))
  simp only [test,id_eq] at hh
  simp only [first,partialFirst,test,id_eq]
  exact hh.trans (by linarith only [hp])

theorem Frame.partial_mean (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) :
    ‖mean p C a r y true - partialMean p C a r y K‖ < 1e-42 := by
  have hp := h.partial_pos hm hy hd
  have hh := quotient (A:=first p C a r y true) (B:=partialFirst p C a r y K)
    (h.positive_real hy true) hp
  have he := mul_le_mul (h.precise_mean hy true) (h.partial_den hm hy hd) (norm_nonneg _)
    (by norm_num)
  apply lt_of_mul_lt_mul_right _ hp.le
  unfold mean partialMean at *
  linarith only [he,hh,h.partial_first hm hy hd,h.partial_lower hm hy hd,
    (Real.exp_pos _).trans (h.outer hy true)]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractKept
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1050000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}
open V11
variable {K : Fin (m+1) → Bool} {u : ℝ}


def keptBulk (p : Parameters) (C : Fin (m+1) → Cell) (a r y : ℝ)
    (K : Fin (m+1) → Bool) (i : Fin (m+1)) :=
  mask (K i) (test p (C i) a r y true (testFactor true (partialMean p C a r y K) y))

def keptSide (p : Parameters) (C : Fin (m+1) → Cell) (a r y : ℝ)
    (K : Fin (m+1) → Bool) (i : Fin (m+1)) (x : ℝ) :=
  mask (K i) (((RealCell (C i) r a x:ℂ)-partialMean p C a r y K)*kernel p (C i) a r y x)

def keptBoth (p : Parameters) (C : Fin (m+1) → Cell) (a r y : ℝ)
    (K : Fin (m+1) → Bool) (k : Fin m) :=
  keptSide p C a r y K k.castSucc (right (C k.castSucc) a) -
    keptSide p C a r y K k.succ (left (C k.succ) a)

theorem Frame.kept_bulk (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) (i : Fin (m+1)) :
    ‖bulk p C a r y true i - keptBulk p C a r y K i‖ ≤
      2e-40 * evidence p C a r y true := by
  have hp := h.real_nonneg y true
  rw [keptBulk,mask]
  split
  · refine (h.sensitivity i true hy _ _).trans ?_
    refine (mul_le_mul (h.partial_mean hm hy hd).le
      (mul_le_mul_of_nonneg_left (h.single i y true) (by norm_num))
      (mul_nonneg (by norm_num) (h.nonnegative i y true)) (by norm_num)).trans ?_
    linarith only [hp]
  next hi =>
    have hi' : K i = false := by simpa using hi
    rw [sub_zero]
    refine (h.test_size (factor_diff _ y).continuous
      (fun _ hz => factor_le hy (h.precise_mean hy true) (hz.trans (by norm_num))) i y true).trans ?_
    linarith only [hp,h.part_drop hy hd hi']

theorem Frame.kept_bulk_norm (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) (i : Fin (m+1)) :
    ‖bulk p C a r y true i/den p C a r y true -
      keptBulk p C a r y K i/partialDen p C a r y K‖ < 3e-40 := by
  have hs : ‖bulk p C a r y true i/den p C a r y true‖ ≤ 1e4 := by
    rw [norm_div,div_le_iff₀ (h.positive_real hy true),h.den_size]
    exact (h.test_size (factor_diff _ y).continuous
      (fun _ hz => factor_le hy (h.precise_mean hy true) (hz.trans (by norm_num))) i y true).trans
        (mul_le_mul_of_nonneg_left (h.single i y true) (by norm_num))
  have hp := h.partial_pos hm hy hd
  have he := mul_le_mul hs (h.partial_den hm hy hd) (norm_nonneg _) (by norm_num)
  have hh := quotient (A:=bulk p C a r y true i) (B:=keptBulk p C a r y K i)
    (h.positive_real hy true) hp
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [he,hh,h.kept_bulk hm hy hd i,h.partial_lower hm hy hd,
    (Real.exp_pos _).trans (h.outer hy true)]

theorem Frame.kept_side (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) (hx : x = left (C i) a ∨ x = right (C i) a) :
    ‖side p C a r y true i x - keptSide p C a r y K i x‖ ≤
      1e-39 * evidence p C a r y true := by
  rw [keptSide,mask]
  split
  · rw [side,←sub_mul,sub_sub_sub_cancel_left,norm_mul,norm_sub_rev]
    exact (mul_le_mul (h.partial_mean hm hy hd).le (h.side_mass hy hx true)
      (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  next hi =>
    have hi' : K i = false := by simpa using hi
    have hu : x ∈ Icc (left (C i) a) (right (C i) a) := by
      rcases hx with hx|hx
      · rw [hx];exact left_mem_Icc.mpr (h.ordered i).le
      rw [hx];exact right_mem_Icc.mpr (h.ordered i).le
    have he : ‖(RealCell (C i) r a x:ℂ) - mean p C a r y true‖ ≤ 91 := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real,Real.norm_eq_abs]
      linarith only [(h.bounds.support i a h.time x hu a h.time).1,h.precise_mean hy true]
    rw [sub_zero,side,norm_mul,kernel_real,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (atom_pos ..)]
    refine (mul_le_mul he (h.atom_drop hy hd hi' hu) (atom_pos ..).le (by norm_num)).trans ?_
    linarith only [h.real_nonneg y true]

theorem Frame.kept_side_norm (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) (hx : x = left (C i) a ∨ x = right (C i) a) :
    ‖side p C a r y true i x/den p C a r y true -
      keptSide p C a r y K i x/partialDen p C a r y K‖ < 2e-39 := by
  have hp := h.partial_pos hm hy hd
  have he := mul_le_mul (h.normalized_side hy hx true) (h.partial_den hm hy hd)
    (norm_nonneg _) (by norm_num)
  have hh := quotient (A:=side p C a r y true i x) (B:=keptSide p C a r y K i x)
    (h.positive_real hy true) hp
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [he,hh,h.kept_side hm hy hd hx,h.partial_lower hm hy hd,
    (Real.exp_pos _).trans (h.outer hy true)]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractClipped
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath
set_option maxRecDepth 32000
set_option maxHeartbeats 1050000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y : ℝ}
    {c : Cell} {i : Fin (m+1)}
open V11
variable {K : Fin (m+1) → Bool} {u : ℝ}

variable {Q : Fin (m+1) → ℝ} {l : ℝ}

def keptRelative (p : Parameters) (C : Fin (m+1) → Cell) (a r y : ℝ)
    (K : Fin (m+1) → Bool) (k : Fin m) (Q : Fin (m+1) → ℝ) (l : ℝ) (i : Fin (m+1)) :=
  ((∑ j, ((Q j-Q i:ℝ):ℂ)*(keptBulk p C a r y K j / partialDen p C a r y K)) +
    keptBoth p C a r y K k / partialDen p C a r y K) / (l:ℂ)

theorem Frame.kept_both (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) (k : Fin m) :
    ‖both p C a r y true k/den p C a r y true -
      keptBoth p C a r y K k/partialDen p C a r y K‖ < 4e-39 := by
  rw [both,keptBoth,sub_div,sub_div,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans_lt
    ((add_lt_add (h.kept_side_norm hm hy hd (i:=k.castSucc) (Or.inr rfl))
      (h.kept_side_norm hm hy hd (i:=k.succ) (Or.inl rfl))).trans_eq (by norm_num))

theorem Frame.kept_scaled (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) (hq : ∀ i, |Q i| ≤ 1.1) (i : Fin (m+1)) :
    ‖scaled p C a r y true Q i -
      (∑ j, ((Q j-Q i:ℝ):ℂ)*(keptBulk p C a r y K j / partialDen p C a r y K))‖ ≤ 9e-39 := by
  have hn : ((m+1:ℕ):ℝ) ≤ 13 := by exact_mod_cast (show m+1 ≤ 13 by omega)
  rw [scaled,←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g:=fun _ => (2.2:ℝ)*3e-40) ?_).trans ?_
  · intro j _
    rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul ((abs_sub _ _).trans ((add_le_add (hq j) (hq i)).trans (by norm_num)))
      (h.kept_bulk_norm hm hy hd j).le (norm_nonneg _) (by norm_num)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [hn]

theorem Frame.kept_relative (h : Frame p C r a) (hm : m ≤ 12) (hy : |y| ≤ 57.45)
    (hd : Distant C a r y K) (k : Fin m) (hq : ∀ i, |Q i| ≤ 1.1)
    (hl : 1.7e-8 ≤ l) (i : Fin (m+1)) :
    ‖relative p C a r y true k Q l i - keptRelative p C a r y K k Q l i‖ < 1e-30 := by
  have hp : 0 < l := lt_of_lt_of_le (by norm_num) hl
  rw [relative_eq,keptRelative,←sub_div,add_sub_add_comm,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hp,div_lt_iff₀ hp]
  refine (norm_add_le _ _).trans_lt ?_
  linarith only [h.kept_scaled hm hy hd hq i,h.kept_both hm hy hd k,hl]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

end
end

-- V14NewGramAbstractRectangle
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
open Parameters V11 V13.Flow V13.FixedPath
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000
set_option Elab.async false
variable {n H : ℕ} {b : Fin n → ℝ} {e : Fin (n+1) → ℝ} {x y : ℝ} {i j : ℤ}

def profile (x : ℝ) := (1+|x|)*Real.exp (0.004*|x|)*gauss x

theorem profile_pos (x : ℝ) : 0 < profile x :=
  mul_pos (mul_pos (by positivity) (Real.exp_pos _)) (mul_pos norm_pos (Real.exp_pos _))

theorem rect (hd : |x-y| ≤ 0.007) : profile x ≤ 1.2 * edge y := by
  have hx : |x| ≤ |y|+0.007 := by linarith only [abs_sub_abs_le_abs_sub x y,hd]
  have ht : y^2 - x^2 ≤ 2*|y| *0.007 := by
    have hh := mul_le_mul_of_nonneg_left (((abs_sub_abs_le_abs_sub y x).trans_eq (abs_sub_comm y x)).trans hd)
      (abs_nonneg y)
    nlinarith only [hh,sq_nonneg (|x| -|y|),sq_abs x,sq_abs y]
  have he : Real.exp (0.004*|x|+ -(x^2/2)) ≤
      1.1 * Real.exp (0.001*y^2+ -(y^2/2)) := by
    have hf : Real.exp 0.04 ≤ 1.1 :=
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le)
    rw [←Real.exp_add,Real.exp_le_exp]
    nlinarith only [hx,ht,sq_nonneg (|y| -5.5),sq_abs y]
  have hm : 1+|x| ≤ 1.01*(1+|y|) := by linarith only [hx,abs_nonneg y]
  have hh := mul_le_mul hm he (Real.exp_pos _).le (by positivity)
  have hh' := mul_le_mul_of_nonneg_right hh norm_pos.le
  rw [Real.exp_add,Real.exp_add] at hh'
  unfold profile edge gauss
  refine le_trans (le_of_eq (by ring :
    (1+|x|)*Real.exp (0.004*|x|)*(unitFactor*Real.exp (-(x^2/2))) =
      (1+|x|)*(Real.exp (0.004*|x|)*Real.exp (-(x^2/2)))*unitFactor)) (hh'.trans ?_)
  have hp := (edge_positive y).le
  unfold edge gauss at hp
  linarith only [hp]

theorem rectangle (hH : 125 ≤ (H:ℝ)) (x : ℝ) :
    (0.82/H)*profile x ≤ 1.2 * ∫ t in Ioc x (x+0.82/H), edge t := by
  have hp : 0 < (H:ℝ) := by linarith only [hH]
  have hl : x ≤ x+0.82/H := le_add_of_nonneg_right (by positivity)
  have he : 0.82/(H:ℝ) ≤ 0.007 := (div_le_iff₀ hp).mpr (by linarith only [hH])
  have hf : Continuous edge := by unfold edge gauss; fun_prop
  have hh := intervalIntegral.integral_mono_on (μ:=volume) hl (f:=fun _ => profile x)
    (g:=fun t => 1.2 * edge t) (continuous_const.intervalIntegrable _ _)
    ((continuous_const.mul hf).intervalIntegrable _ _) (fun t ht =>
      rect (abs_le.mpr ⟨by linarith only [ht.2,he],by linarith only [ht.1]⟩))
  rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hl] at hh
  exact hh

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end

-- V14NewGramAbstractMeshTotal
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic
open Parameters V11 V13.Flow V13.FixedPath
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000
set_option Elab.async false
variable {n H : ℕ} {b : Fin n → ℝ} {e : Fin (n+1) → ℝ} {x y : ℝ} {i j : ℤ}


theorem area {d : ℤ → ℝ} (hH : 125 ≤ (H:ℝ)) (hd : ∀ i j, i < j → d i + 0.82/H ≤ d j) :
    0.82/(H:ℝ) * (∑ k ∈ mesh H, profile (d k)) ≤ 1.2*2.01 := by
  let D := fun k => Ioc (d k) (d k+0.82/H)
  have hw : PairwiseDisjoint (↑(mesh H) : Set ℤ) D := by
    intro i _ j _ hne
    rw [Function.onFun,Set.disjoint_left]
    intro x hi hj
    rcases (show i < j ∨ j < i by omega) with hij|hji
    · exact (not_lt_of_ge (hi.2.trans (hd i j hij)) hj.1)
    exact (not_lt_of_ge (hj.2.trans (hd j i hji)) hi.1)
  have he := integral_biUnion_finset (mesh H) (fun _ _ => measurableSet_Ioc)
    hw (fun _ _ => integral.1.integrableOn)
  have hh := (setIntegral_le_integral (s:=⋃ k ∈ mesh H, D k)
    integral.1 (.of_forall fun x => (edge_positive x).le)).trans integral.2
  unfold D at hh
  rw [he] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num))
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => rectangle hH (d k)

variable [NeZero n]

theorem Admissible.gaps (h : Admissible b e) (hH : 125 ≤ (H:ℝ)) (u : ℝ) :
    ∀ i j, i < j → realY b e (place H i)-u + 0.82/H ≤ realY b e (place H j)-u := by
  intro i j hij
  have hp : 0 < (H:ℝ) := by linarith only [hH]
  have hi : place H i ≤ place H j := div_le_div_of_nonneg_right (by exact_mod_cast hij.le) hp.le
  have hh := (h.difference (by norm_num : |(0:ℝ)| ≤ 0.070) hi).1
  rw [zero,zero] at hh
  have hl : 0.82/(H:ℝ) ≤ 0.82*(place H j-place H i) := by
    rw [place,place,←sub_div,←mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hp.le
    linarith only [show (i:ℝ)+1 ≤ (j:ℝ) by exact_mod_cast (show i+1 ≤ j by omega)]
  linarith only [hl,hh]

theorem Admissible.observation_profile (h : Admissible b e) (hH : 125 ≤ (H:ℝ)) (u : ℝ) :
    observation (sample b e (fun y => profile (y-u))) H < 6 := by
  have hp : 0 < (H:ℝ) := by linarith only [hH]
  have he := area hH (h.gaps hH u)
  rw [div_mul_eq_mul_div,div_le_iff₀ hp] at he
  have hh : (∑ k ∈ mesh H, sample b e (fun y => profile (y-u)) (place H k)) ≤
      1.18*(∑ k ∈ mesh H, profile (realY b e (place H k)-u)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (profile_pos _).le
    simpa only [speed,line,Complex.ofReal_zero,zero_mul,add_zero]
      using (h.progress (by norm_num : |(0:ℝ)| ≤ 0.070) (place H k)).2.le
  rw [observation,div_lt_iff₀ hp]
  linarith only [he,hh,hp]

end Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic

end
end
