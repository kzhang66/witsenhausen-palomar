/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP52SourceNodes
public import WitsBenchmark.CP51Local_T
public import WitsBenchmark.V14NewGramAbstractArc

@[expose] public section

section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion
set_option maxRecDepth 22000
set_option maxHeartbeats 11500000
set_option Elab.async false
open V13.FixedPath

theorem sharpened :
    (∀ j : Fin 48, 3*meshScale < 1000*weightW j) ∧
    800*(rootW 0+meshScale) < meshScale ∧
    800*(meshScale-rootW 47) < meshScale := by decide +kernel

theorem nodes (j : Fin 48) : 0.003 < ruleCoeff j ∧ |ruleNode j| < 1 := by
  have h : 3*(meshScale:ℝ) < 1000*weightW j := by exact_mod_cast sharpened.1 j
  refine ⟨?_,(nodes_checked j).2⟩
  rw [ruleCoeff,lt_div_iff₀ ruleScale_pos]
  linarith only [h]

theorem endpoints : ruleNode 0-(-1) < 1/800 ∧ 1-ruleNode 47 < 1/800 := by
  have hw : 800*((rootW 0:ℝ)+meshScale) < (meshScale:ℝ) ∧
      800*((meshScale:ℝ)-rootW 47) < (meshScale:ℝ) := by
    exact_mod_cast sharpened.2
  rw [ruleNode,ruleNode,sub_lt_iff_lt_add,sub_lt_comm,div_lt_iff₀ ruleScale_pos,
    lt_div_iff₀ ruleScale_pos]
  constructor <;> linarith only [hw.1,hw.2]

theorem weights : ∑ j, |ruleCoeff j| ≤ 2.001 := by
  have hm := (abs_lt.mp (rule_moments 0 (by decide))).2
  rw [monomial_exact] at hm
  unfold discreteW at hm
  simp only [pow_zero,mul_one] at hm
  have hw (j) : |ruleCoeff j| = ruleCoeff j :=
    abs_of_pos (lt_trans (by norm_num) (nodes j).1)
  simp only [hw]
  norm_num [targetMoment] at hm
  linarith only [hm]

theorem exact_rule :
    (∀ j : Fin 48, 0.003 < ruleCoeff j ∧ |ruleNode j| < 1) ∧
    (∀ j : Fin 47, 0 < ruleNode j.succ-ruleNode j.castSucc ∧
      ruleNode j.succ-ruleNode j.castSucc < 1/13) ∧
    (ruleNode 0-(-1) < 1/800 ∧ 1-ruleNode 47 < 1/800) ∧
    (∀ k : ℕ, k < 96 → |discrepancy ruleNode ruleCoeff (fun z => z^k)| < 1/10^76) :=
  ⟨nodes,rule_steps,endpoints,rule_moments⟩

theorem error_abs {f : ℝ → ℝ} {b : ℝ} (hf : ∀ z, |z| ≤ 1 → |f z| ≤ b) :
    |discrepancy ruleNode ruleCoeff f| ≤ 4.001*b := by
  have hb := (abs_nonneg (f 0)).trans (hf 0 (by norm_num))
  have hi : |∫ z in (-1:ℝ)..1, f z| ≤ b*2 := by
    rw [←Real.norm_eq_abs,show (2:ℝ) = |(1:ℝ) - -1| by norm_num]
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro z hz
    rw [Real.norm_eq_abs]
    refine hf z ?_
    rw [abs_le,←Set.mem_Icc,←uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact uIoc_subset_uIcc hz
  have hs : |∑ j, ruleCoeff j*f (ruleNode j)| ≤ 2.001*b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right weights hb)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf _ (nodes j).2.le) (abs_nonneg _)
  exact (abs_sub _ _).trans (by linarith only [hi,hs])

end Wits.Gaussian.V14.Phase.Ellipse.Motion

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion
set_option maxRecDepth 27000
set_option maxHeartbeats 17000000
set_option Elab.async false
open V13.FixedPath
variable {B : ℝ} {F : ℂ → ℂ}

def ratio : ℝ := (28/5:ℝ)⁻¹
def poly (a : ℕ → ℂ) (x : ℝ) := ∑ k ∈ Finset.range 96, (a k).re*cheb k x

theorem poly_discrepancy (hB : 0 < B) (a : ℕ → ℂ)
    (h : ∀ k < 96, ‖a k‖ ≤ 2.00002*B*ratio^k) :
    |discrepancy ruleNode ruleCoeff (poly a)| ≤ 4*B/10^76 := by
  have he : discrepancy ruleNode ruleCoeff (poly a) =
      ∑ k ∈ Finset.range 96, (a k).re * discrepancy ruleNode ruleCoeff (cheb k) :=
    linear_comb _ _ cheb_cont
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hg : 0 < growth := lt_of_lt_of_le zero_lt_one growth_bounds.1
  have hp : 0 < ratio := by norm_num [ratio]
  have hr : growth*ratio < 1 := by unfold ratio; norm_num; linarith only [growth_bounds.2]
  have hs : ∑ k ∈ Finset.range 96, (growth*ratio)^k ≤ 1.9 := by
    refine (geometric_sum (by positivity) hr 96).trans ?_
    rw [←one_div,div_le_iff₀ (by linarith only [hr] : 0 < 1-growth*ratio)]
    unfold ratio
    norm_num
    linarith only [growth_bounds.2]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 2.00002*B/10^76 by positivity)).trans (by linarith only [hB]))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [abs_mul]
  refine (mul_le_mul ((Complex.abs_re_le_norm _).trans (h k (Finset.mem_range.mp hk)))
    (basis_error rule_checked (Finset.mem_range.mp hk)) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

theorem approximate96 (hf : DifferentiableOn ℂ F (Metric.closedBall 0 3.5))
    (hb : ∀ t, ‖F (jouk (circle56 t))‖ ≤ B) (hB : 0 < B) :
    ∃ a : ℕ → ℂ,
      (∀ k < 96, ‖a k‖ ≤ 2.00002*B*ratio^k) ∧
      ∀ x : ℝ, |x| ≤ 1 → |(F x).re-poly a x| ≤
        (B*ratio^96)/100000 + 2.00002*(B*ratio^96)*(28/23) := by
  let δ := B*ratio^96/100000
  have hp : 0 < ratio := by norm_num [ratio]
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : δ ≤ B/100000 := by
    unfold δ
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hB.le (pow_le_one₀ hp.le (by norm_num [ratio]))) (by norm_num)
  obtain ⟨N,a,h₁,h₂⟩ := finite_approx hf hb hd 96
  have hh (k) (hk : k < 96+N) : ‖a k‖ ≤ 2.00002*B*ratio^k :=
    le_trans (h₁ k hk) (mul_le_mul_of_nonneg_right (by linarith only [hδ]) (by positivity))
  refine ⟨a,fun k hk => hh k (by omega),?_⟩
  intro x hx
  have h₃ := h₂ (x:ℂ) (by rw [Complex.norm_real,Real.norm_eq_abs]; exact hx.trans (by norm_num))
  have h₄ : ‖∑ k ∈ Finset.range N, a (96+k)*T (96+k) x‖ ≤ 2.00002*(B*ratio^96)*(28/23) := by
    refine terms_bound (a:=fun k => a (96+k)) N hx (by positivity) ?_ 96
    intro k hk
    refine (hh (96+k) (by omega)).trans_eq ?_
    unfold ratio
    rw [pow_add]
    ring
  rw [Finset.sum_range_add,←sub_sub] at h₃
  have ht := norm_add_le (F x-(∑ k ∈ Finset.range 96, a k*T k x) -
      (∑ k ∈ Finset.range N, a (96+k)*T (96+k) x))
      (∑ k ∈ Finset.range N, a (96+k)*T (96+k) x)
  rw [sub_add_cancel] at ht
  have he : (F x).re-poly a x = (F x-(∑ k ∈ Finset.range 96, a k*T k x)).re := by
    simp only [Complex.sub_re,poly,Complex.re_sum,realT,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
  rw [he]
  exact (Complex.abs_re_le_norm _).trans (ht.trans (add_le_add h₃.le h₄))

theorem error56 (hf : DifferentiableOn ℂ F (Metric.closedBall 0 3.5))
    (hb : ∀ t, ‖F (jouk (circle56 t))‖ ≤ B) (hB : 0 < B) :
    |discrepancy ruleNode ruleCoeff (fun z => (F z).re)| ≤
      B*(8.01*ratio^96/(1-ratio)+4/10^76) ∧
    B*(8.01*ratio^96/(1-ratio)+4/10^76) < 3e-71*B := by
  obtain ⟨a,ha,ht⟩ := approximate96 hf hb hB
  let f := fun z : ℝ => (F z).re
  have hi : IntervalIntegrable f volume (-1:ℝ) 1 := by
    have hc := hf.continuousOn.comp (Complex.continuous_ofReal.continuousOn
      (s:=uIcc (-1:ℝ) 1)) (by
        intro y hy
        rw [Metric.mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
        rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hy
        exact (abs_le.mpr hy).trans (by norm_num))
    exact (Complex.continuous_re.comp_continuousOn hc).intervalIntegrable
  have hp : IntervalIntegrable (poly a) volume (-1:ℝ) 1 := by
    have hc : Continuous (poly a) :=
      continuous_finsetSum _ fun k _ => continuous_const.mul (cheb_cont k)
    exact hc.intervalIntegrable _ _
  have he := error_abs (f:=fun z => f z-poly a z) ht
  rw [discrepancy_sub hi hp] at he
  have hs := abs_add_le
    (discrepancy ruleNode ruleCoeff f - discrepancy ruleNode ruleCoeff (poly a))
    (discrepancy ruleNode ruleCoeff (poly a))
  rw [sub_add_cancel] at hs
  constructor
  · refine hs.trans ((add_le_add he (poly_discrepancy hB a ha)).trans ?_)
    unfold ratio
    norm_num
    linarith only [hB]
  rw [mul_comm B]
  exact mul_lt_mul_of_pos_right (by norm_num [ratio]) hB

end Wits.Gaussian.V14.Phase.Ellipse.Motion

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion
set_option maxRecDepth 22000
set_option maxHeartbeats 11500000
set_option Elab.async false
open V13.FixedPath

/- V14PhaseEllipseMap, with the bounds and displacements on the
   moving comparison ellipse. -/
theorem wide_radius (t : ℝ) : ‖jouk (circle56 t)‖ ≤ 2.89 := by
  rw [jouk,norm_div]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_inv,Motion.circle_norm]
  norm_num

theorem narrow_radius (t : ℝ) : |(jouk (circle56 t)).im| ≤ (759/280) := by
  have he : (jouk (circle56 t)).im = (759/280)*(mode 1 t).im := by
    rw [jouk,circle56,mul_inv,Complex.inv_eq_conj (mode_norm 1 t)]
    rw [show (28/5:ℂ) = ((28/5:ℝ):ℂ) by norm_num,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,
      ←Complex.ofReal_inv,Complex.div_ofReal_im]
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.conj_im]
    ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<(759/280))]
  exact mul_le_of_le_one_right (by norm_num)
    ((Complex.abs_im_le_norm _).trans_eq (mode_norm 1 t))

variable {a b : ℝ}

variable {a b : ℝ}

theorem affine_bounds (ha : a < b) (hl : b-a < 13.1) (t : ℝ) :
    |(affine a b (jouk (circle56 t))).im| < 17.8 ∧
    a-12.5 < (affine a b (jouk (circle56 t))).re ∧
    (affine a b (jouk (circle56 t))).re < b+12.5 := by
  have hp : 0 < (b-a)/2 := by linarith
  simp only [affine,Complex.add_im,Complex.add_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero,abs_mul,abs_of_pos hp]
  have hm := mul_le_mul_of_nonneg_left (narrow_radius t) hp.le
  obtain ⟨hx,hy⟩ := abs_le.mp ((Complex.abs_re_le_norm _).trans (wide_radius t))
  have hs := mul_le_mul_of_nonneg_left hx hp.le
  have hu := mul_le_mul_of_nonneg_left hy hp.le
  refine ⟨?_,?_,?_⟩ <;> linarith only [hl,hm,hs,hu]

theorem back_radius (hl : 6.5 < b-a) {r s : ℝ} (hr : |r| ≤ 0.45)
    (hs : |s| ≤ 0.45) (t : ℝ) :
    ‖back a b (affine (a+r) (b+s) (jouk (circle56 t)))‖ < 3.5 := by
  have hp : 0 < b-a := by linarith
  have hd : (((b-a:ℝ):ℂ)) ≠ 0 := by exact_mod_cast hp.ne'
  let z := jouk (circle56 t)
  have he : back a b (affine (a+r) (b+s) z) =
      z+((((s-r:ℝ):ℂ)*z+((s+r:ℝ):ℂ))/((b-a:ℝ):ℂ)) := by
    rw [back,affine]
    push_cast at hd ⊢
    field_simp
    ring
  have hr' := (abs_sub s r).trans (add_le_add hs hr)
  have hs' := (abs_add_le s r).trans (add_le_add hs hr)
  rw [he]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  have h₁ : ‖((s-r:ℝ):ℂ)*z+((s+r:ℝ):ℂ)‖ ≤ (0.45+0.45)*(2.89)+(0.45+0.45) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul hr' (wide_radius t) (norm_nonneg _) (by norm_num)) hs'
  have h₂ : ‖((s-r:ℝ):ℂ)*z+((s+r:ℝ):ℂ)‖/(b-a) ≤ 0.54 := by
    rw [div_le_iff₀ hp]
    linarith only [h₁,hl]
  exact (add_le_add (wide_radius t) h₂).trans_lt (by norm_num)


theorem back_fixed (hl : 3.5 < b-a) (t : ℝ) :
    ‖back a b (affine a b (jouk (circle56 t)))‖ < 3.5 := by
  have hd : (((b-a:ℝ):ℂ)) ≠ 0 := by exact_mod_cast (lt_trans (by norm_num) hl).ne'
  have he (z : ℂ) : back a b (affine a b z) = z := by
    rw [back,affine]
    push_cast at hd ⊢
    field_simp
    ring
  rw [he]
  exact (wide_radius t).trans_lt (by norm_num)

end Wits.Gaussian.V14.Phase.Ellipse.Motion

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
open Central Parameters MovingPanels
set_option maxRecDepth 24000
set_option maxHeartbeats 11000000
set_option Elab.async false

/-- The real input and output at each bulk quadrature node. Rows of
    the lifted matrix have already been divided by their own scales. -/
structure Samples (n r : ℕ) where
  mass : Fin r → ℝ
  dev : Fin r → ℝ
  lift : Fin r → Fin n → ℝ
  mid : Fin r → Fin n → ℝ
  radius : Fin r → Fin n → ℝ

variable {n r : ℕ} {P : Panel} {S : Samples n r} {w : Fin r → ℝ}
    {g : Fin r → Fin n → ℝ} {U F B G : Fin n → Fin n → ℝ}

def Fits (S : Samples n r) (w : Fin r → ℝ) (g : Fin r → Fin n → ℝ) :=
  ∀ b, 0 ≤ S.mass b ∧ |w b-S.mass b| ≤ S.dev b ∧ ∀ j, |g b j-S.mid b j| ≤ S.radius b j

def mixedSum (w : Fin r → ℝ) (A g : Fin r → Fin n → ℝ) (i j : Fin n) :=
  ∑ b, w b * g b j * A b i

def devSum (S : Samples n r) (i j : Fin n) :=
  ∑ b, |S.lift b i| * (S.mass b * S.radius b j + S.dev b * (|S.mid b j|+S.radius b j))

def height (S : Samples n r) (b : Fin r) (j : Fin n) := |S.mid b j|+S.radius b j
def squareSum (S : Samples n r) (i j : Fin n) :=
  ∑ b, (S.mass b + S.dev b) * height S b i * height S b j

theorem Fits.height (h : Fits S w g) (b : Fin r) (i : Fin n) : |g b i| ≤ height S b i := by
  have h' := abs_add_le (S.mid b i) (g b i-S.mid b i)
  rw [show S.mid b i + (g b i-S.mid b i) = g b i by ring] at h'
  exact h'.trans (add_le_add le_rfl ((h b).2.2 i))

theorem Fits.mixed (h : Fits S w g) (i j : Fin n) :
    |mixedSum w S.lift g i j - mixedSum S.mass S.lift S.mid i j| ≤ devSum S i j := by
  unfold mixedSum devSum
  rw [←Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b _ => ?_)
  rw [←sub_mul,abs_mul,mul_comm _ |S.lift b i|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [show w b*g b j-S.mass b*S.mid b j =
    S.mass b*(g b j-S.mid b j)+(w b-S.mass b)*g b j by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (h b).1]
    exact mul_le_mul_of_nonneg_left ((h b).2.2 j) (h b).1
  rw [abs_mul]
  exact mul_le_mul (h b).2.1 (h.height b j) (abs_nonneg _) ((abs_nonneg _).trans (h b).2.1)

theorem Fits.squares (h : Fits S w g) (i j : Fin n) :
    |mixedSum w g g i j| ≤ squareSum S i j := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  have hw : |w b| ≤ S.mass b + S.dev b := by
    have h' := abs_add_le (S.mass b) (w b-S.mass b)
    rw [show S.mass b + (w b-S.mass b) = w b by ring,abs_of_nonneg (h b).1] at h'
    exact h'.trans (add_le_add le_rfl (h b).2.1)
  rw [abs_mul,abs_mul,mul_right_comm]
  have hw' := (abs_nonneg _).trans hw
  exact mul_le_mul (mul_le_mul hw (h.height b i) (abs_nonneg _) hw') (h.height b j)
    (abs_nonneg _) (mul_nonneg hw' ((abs_nonneg _).trans (h.height b i)))

/-- A one-sided price at the diagonal and absolute off-diagonal bounds
    for the cut terms. They do not include any bulk entry. -/
def Cuts (B R : Fin n → Fin n → ℝ) :=
  ∀ i j, if i = j then R i j ≤ B i j else |B i j| ≤ R i j

def Recorded (P : Panel) (S : Samples n r) (R : Fin n → Fin n → ℝ) :=
  ∀ i j, let M := mixedSum S.mass S.lift S.mid i j
         let δ := devSum S i j
         let ρ := (MovingPanels.rad P i.val j.val:ℝ)/MovingPanels.D
         (center P i j - ρ ≤ M - δ + (if i = j then R i j else -R i j)) ∧
         (i ≠ j → M + δ + R i j ≤ center P i j + ρ) ∧
         squareSum S i j ≤ (MovingPanels.gram P i.val j.val:ℝ)/MovingPanels.D

theorem from_samples {R : Fin n → Fin n → ℝ}
    (h : Fits S w g) (hr : Recorded P S R) (hb : Cuts B R)
    (hu : ∀ i j, |U i j - mixedSum w S.lift g i j| ≤ 1e-25)
    (hg : ∀ i j, |G i j - mixedSum w g g i j| ≤ 1e-25) :
    LowerEntry P (fun i j => U i j+B i j) ∧ UpperEntry P G := by
  constructor
  · intro i j
    have h₀ : (if i = j then R i j else -R i j) ≤ B i j := by
      specialize hb i j
      split
      · next e => simpa only [e,↓reduceIte] using hb
      next e =>
        rw [if_neg e] at hb
        exact (abs_le.mp hb).1
    constructor
    · unfold err
      linarith only [(hr i j).1,h₀,(abs_le.mp (hu i j)).1,(abs_le.mp (h.mixed i j)).1]
    intro hn
    specialize hb i j
    rw [if_neg hn] at hb
    unfold err
    linarith only [(hr i j).2.1 hn,(abs_le.mp hb).2,
      (abs_le.mp (hu i j)).2,(abs_le.mp (h.mixed i j)).2]
  intro i j
  have he := abs_add_le (mixedSum w g g i j) (G i j - mixedSum w g g i j)
  rw [show mixedSum w g g i j + (G i j - mixedSum w g g i j) = G i j by ring] at he
  exact he.trans (add_le_add ((h.squares i j).trans (hr i j).2.2) (hg i j))

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
open Central Parameters V13.Flow V13.FixedPath Phase.Ellipse Phase.Ellipse.Motion
set_option maxRecDepth 28000
set_option maxHeartbeats 14200000
set_option Elab.async false
variable {n m : ℕ} {p : Parameters} {t : ℝ} {C : Fin (m+1) → Cell}

def span (l r : ℝ) := (r-l)/2
def mapped (l r x : ℝ) := span l r * x + (l+r)/2

def AnalyticRow (l r : ℝ) (f : ℝ → ℝ) :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.closedBall 0 3.5) ∧
    (∀ a, ‖F (Phase.Ellipse.jouk (circle56 a))‖ ≤ 1e42) ∧
    ∀ x : ℝ, (F x).re = span l r * f (mapped l r x)

theorem source_rule {l r : ℝ} {f : ℝ → ℝ} (hl : l < r) (h : AnalyticRow l r f) :
    |(∫ x in l..r, f x) -
      ∑ j : Fin 48, ruleCoeff j * (span l r * f (mapped l r (ruleNode j)))| < 3e-29 := by
  obtain ⟨F,hf,hb,he⟩ := h
  have h' := error56 hf hb (by norm_num)
  have ha : span l r ≠ 0 := (div_pos (sub_pos.mpr hl) (by norm_num : (0:ℝ)<2)).ne'
  have h₁ : span l r*(-1)+(l+r)/2 = l := by unfold span; ring
  have h₂ : span l r*1+(l+r)/2 = r := by unfold span; ring
  have hi : (∫ x in (-1:ℝ)..1, span l r * f (mapped l r x)) = ∫ x in l..r, f x := by
    unfold mapped
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_add f ha,
      h₁,h₂,smul_eq_mul,mul_inv_cancel_left₀ ha]
  have HH := h'.1.trans_lt h'.2
  unfold Phase.Ellipse.discrepancy at HH
  simp only [he,hi] at HH
  rw [abs_sub_comm]
  exact HH.trans_le (by norm_num : (3e-71:ℝ)*1e42 ≤ 3e-29)

abbrev Site (m : ℕ) := Fin ((m+1)*48)
def ix (b : Site m) : Fin (m+1) × Fin 48 := finProdFinEquiv.symm b

def location (C : Fin (m+1) → Cell) (t : ℝ) (b : Site m) :=
  mapped (left (C (ix b).1) t) (right (C (ix b).1) t) (ruleNode (ix b).2)

def mass (p : Parameters) (C : Fin (m+1) → Cell) (t : ℝ) (b : Site m) :=
  ruleCoeff (ix b).2 * span (left (C (ix b).1) t) (right (C (ix b).1) t) *
    dens p (location C t b)

def samples (C : Fin (m+1) → Cell) (t : ℝ) (U : Fin n → V13.Flow.Rows m)
    (b : Site m) (i : Fin n) := U i (ix b).1 (location C t b)

def AnalyticPair (p : Parameters) (C : Fin (m+1) → Cell) (t : ℝ)
    (U V : Fin n → V13.Flow.Rows m) :=
  ∀ i j k, AnalyticRow (left (C k) t) (right (C k) t) (fun x => U i k x*V j k x*dens p x)

theorem pair_rule (hm : m ≤ 12) (hs : ∀ k, left (C k) t < right (C k) t)
    {U V : Fin n → V13.Flow.Rows m} (h : AnalyticPair p C t U V) (i j : Fin n) :
    |pairing C (dens p) t (U i) (V j) -
      mixedSum (mass p C t) (samples C t U) (samples C t V) i j| ≤ 1e-25 := by
  let f (k : Fin (m+1)) (x : ℝ) := U i k x*V j k x*dens p x
  let data (k : Fin (m+1)) (a : Fin 48) := ruleCoeff a *
    (span (left (C k) t) (right (C k) t) *
      f k (mapped (left (C k) t) (right (C k) t) (ruleNode a)))
  have he : mixedSum (mass p C t) (samples C t U) (samples C t V) i j =
      ∑ k, ∑ a, data k a := by
    unfold mixedSum
    rw [← Fintype.sum_prod_type (fun b : Fin (m+1) × Fin 48 => data b.1 b.2)]
    refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun b => ?_
    dsimp only [mass,samples,location,data,ix,f]
    ring
  rw [he,pairing,←Finset.sum_sub_distrib]
  have hn : ((m+1:ℕ):ℝ) ≤ 13 := by exact_mod_cast (show m+1 ≤ 13 by omega)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum fun k _ => (source_rule (hs k) (h i j k)).le) ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [hn]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
open Central Parameters V13.Flow Phase.Ellipse Phase.Ellipse.Motion
set_option maxRecDepth 29000
set_option maxHeartbeats 17500000
set_option Elab.async false
variable {n m : ℕ} {l r : ℝ} {p : Parameters} {t : ℝ} {C : Fin (m+1) → Cell}

def normal : ℝ := (Real.sqrt (2*Real.pi))⁻¹/5

def jac (l r : ℝ) (z : ℂ) :=
  ((span l r * normal : ℝ):ℂ)*Complex.exp (-(affine l r z ^ 2)/50)

theorem jac_diff (l r : ℝ) : Differentiable ℂ (jac l r) := by
  unfold jac affine
  fun_prop

theorem jac_real (hp : p.σ = 5) (l r x : ℝ) :
    jac l r x = ((span l r * dens p (mapped l r x) : ℝ):ℂ) := by
  rw [dens_eq hp,←mul_assoc,jac]
  have he : affine l r x = ((mapped l r x:ℝ):ℂ) := by
    rw [mapped,span,affine,add_comm l r]
    push_cast
    rfl
  simp only [he,normal,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_div,
    Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_ofNat]

theorem jac_bound (hl : l < r) (hu : r-l < 13.1) (a : ℝ) :
    ‖jac l r (jouk (circle56 a))‖ < 1e4 := by
  have hs : 0 < span l r := div_pos (sub_pos.mpr hl) (by norm_num)
  have hm : span l r < 6.55 := by unfold span; linarith only [hu]
  have h₀ : 0 < normal := by unfold normal; positivity
  have h₁ : normal < 0.08 := by unfold normal; linarith only [Gap.Lift.normal_high]
  let z := affine l r (jouk (circle56 a))
  have hz : |z.im| < 17.8 := (Motion.affine_bounds hl hu a).1
  have hi : (-(z^2)/50).re < 7 := by
    rw [show (50:ℂ)=((50:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,
      Complex.neg_re,pow_two,Complex.mul_re]
    have h := pow_le_pow_left₀ (abs_nonneg _) hz.le 2
    rw [sq_abs] at h
    nlinarith only [h,sq_nonneg z.re]
  have h₂ : Real.exp 7 ≤ 3^7 := by
    rw [show (7:ℝ) = (7:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [Real.exp_one_lt_d9]) _
  rw [jac,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    Complex.norm_exp]
  have hh : span l r * normal ≤ 6.55*0.08 := mul_le_mul hm.le h₁.le h₀.le (by norm_num)
  exact lt_of_le_of_lt (mul_le_mul hh ((Real.exp_le_exp.mpr hi.le).trans h₂)
    (Real.exp_pos _).le (by norm_num)) (by norm_num)

def AnalyticColumn (l r : ℝ) (f : ℝ → ℝ) :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.closedBall 0 3.5) ∧
    (∀ a, ‖F (jouk (circle56 a))‖ ≤ 1e19) ∧ ∀ x : ℝ, F x = (f (mapped l r x) : ℂ)

theorem constant_column (l r : ℝ) {q : ℝ} (hq : |q| ≤ 1e19) :
    AnalyticColumn l r (fun _ => q) := by
  refine ⟨fun _ => (q:ℂ),differentiableOn_const _,fun _ => ?_,fun _ => rfl⟩
  simpa only [Complex.norm_real,Real.norm_eq_abs] using hq

theorem product_columns (hp : p.σ = 5) (hl : l < r) (hu : r-l < 13.1)
    {u v : ℝ → ℝ} (h : AnalyticColumn l r u) (h' : AnalyticColumn l r v) :
    AnalyticRow l r (fun x => u x*v x*dens p x) := by
  obtain ⟨U,hU,bU,eU⟩ := h
  obtain ⟨V,hV,bV,eV⟩ := h'
  refine ⟨fun z => U z*V z*jac l r z,(hU.mul hV).mul (jac_diff _ _).differentiableOn,?_,?_⟩
  · intro a
    rw [norm_mul,norm_mul]
    exact le_trans (mul_le_mul
      (mul_le_mul (bU a) (bV a) (norm_nonneg _) (by norm_num))
      (jac_bound hl hu a).le (norm_nonneg _) (by norm_num)) (by norm_num)
  intro x
  dsimp only
  rw [eU,eV,jac_real hp,←Complex.ofReal_mul,←Complex.ofReal_mul,Complex.ofReal_re]
  ring

def Columns (C : Fin (m+1) → Cell) (t : ℝ) (U : Fin n → V13.Flow.Rows m) :=
  ∀ i k, AnalyticColumn (left (C k) t) (right (C k) t) (U i k)

theorem from_columns (hp : p.σ = 5) (hw : Trial.Widths C) (ht : t ∈ Icc (0:ℝ) 1)
    {U V : Fin n → V13.Flow.Rows m} (hu : Columns C t U) (hv : Columns C t V) :
    AnalyticPair p C t U V := by
  intro i j k
  have hh := hw.moved ht k
  exact product_columns hp hh.1 hh.2 (hu i k) (hv j k)

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
open Central Parameters V13.Flow Zone MovingPanels
set_option maxRecDepth 30000
set_option maxHeartbeats 19000000
set_option Elab.async false
variable {n m : ℕ} {c v l : Fin n → ℝ} {a t : ℝ} {p : Parameters}
    {C : Fin (m+1) → Cell} {sel : Fin n → Fin m} {P : Panel}

/-- Only the scaled derivative columns still require analytic continuation.
    The samples are evaluated using the continuous posterior on actual
    source nodes, before an observation discretization is introduced. -/
def Evaluation (p : Parameters) (P : Panel) (l : Fin n → ℝ)
    (sel : Fin n → Fin m) (C : Fin (m+1) → Cell) (t a : ℝ) :=
  let A : Fin (m+1) → Fin n → ℝ := qentry P
  let g := gcol p C sel A l a
  Columns C t g ∧
    ∃ (S : Samples n ((m+1)*48)) (R : Fin n → Fin n → ℝ),
      S.lift = samples C t (qcol A l) ∧
      Fits S (mass p C t) (samples C t g) ∧
      Cuts (boundary p C sel A l t a) R ∧ Recorded P S R

def AllNodes (p : Parameters) (P : Panel) (l : Fin n → ℝ)
    (sel : Fin n → Fin m) (C : Fin (m+1) → Cell) :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) 1, Evaluation p P l sel C t a

theorem from_nodes (hp : p.σ = 5) (hm : m ≤ 12) (hw : Trial.Widths C)
    (hh : ∀ i : Fin (m+1), ∀ j : Fin n, |qentry P i j / l j| ≤ 1e19)
    (ht : t ∈ Icc (0:ℝ) 1) (h : Evaluation p P l sel C t a) :
    LowerEntry P (mixed p C sel (qentry P) l t a) ∧
    UpperEntry P (squares p C sel (qentry P) l t a) := by
  obtain ⟨hg,S,R,he,hf,hb,hr⟩ := h
  let A : Fin (m+1) → Fin n → ℝ := qentry P
  have hq : Columns C t (qcol A l) := fun i k => constant_column _ _ (hh k i)
  have hs (k) := (hw.moved ht k).1
  refine from_samples (U:=bulk p C sel A l t a) hf hr hb ?_ ?_
  · rw [he]
    exact pair_rule hm hs (from_columns hp hw ht hq hg)
  exact pair_rule hm hs (from_columns hp hw ht hg hg)

theorem entries (hp : p.σ = 5) (hm : m ≤ 12) (hw : Trial.Widths C)
    (hh : ∀ i : Fin (m+1), ∀ j : Fin n, |qentry P i j / l j| ≤ 1e19)
    (h : AllNodes p P l sel C) : Entries p P l sel C :=
  ⟨fun t ht a ha => (from_nodes hp hm hw hh ht (h t ht a ha)).1,
    fun t ht a ha => (from_nodes hp hm hw hh ht (h t ht a ha)).2⟩

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix

end
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 MovingPanels
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 29000
set_option Elab.async false
variable {p : Parameters} {θ : ℝ} {c : Cut → ℝ}

/-- Each evaluation uses 13*48 actual source nodes and the true posterior.
    The second coordinate is the time of differentiation. -/
def PhysicalEvaluation (p : Parameters) (θ : ℝ) (c : Cut → ℝ) : Prop :=
  (∀ t ∈ Ioo (0:ℝ) 1, ∀ a ∈ Ioo (0:ℝ) t,
    Moving.Matrix.Evaluation p panel_local_0 lam Moving.longSel (state θ c) t a) ∧
  (∀ a ∈ Icc (0:ℝ) 1,
    Moving.Matrix.Evaluation p panel_local_0 lam Moving.longSel (state θ c) 1 a)

theorem entries_from_evaluation (hσ : p.σ = 5) (ht : |θ-phase| ≤ 0.003)
    (hc : Moved c (refcut θ)) (he : PhysicalEvaluation p θ c) : PhysicalEntries p θ c := by
  have hw := physical_widths ht hc
  constructor
  · intro t htt a ha
    exact (Moving.Matrix.from_nodes hσ (by decide) hw physical_coefficients
      (Ioo_subset_Icc_self htt) (he.1 t htt a ha)).1
  intro a ha
  exact (Moving.Matrix.from_nodes hσ (by decide) hw physical_coefficients
    (by norm_num : (1:ℝ) ∈ Icc (0:ℝ) 1) (he.2 a ha)).2

theorem enclosure_from_evaluation (hσ : p.σ = 5) (ht : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) (he : PhysicalEvaluation p θ c) : Enclosure p θ c :=
  enclosure_from_entries hσ ht hc
    (entries_from_evaluation hσ (ht.trans (by norm_num)) hc he)

theorem physical_box_from_evaluation (hσ : p.σ = 5) (ht : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) (he : (∃ i, diffcut c θ i ≠ 0) → PhysicalEvaluation p θ c) :
    Enclosure p θ c :=
  enclosure_of_nonzero hc fun hv => enclosure_from_evaluation hσ ht hc (he hv)
end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {θ x : ℝ}

def boundaryActual (θ : ℝ) (i : Cell) (x : ℝ) :=
  row0 false (fitted0 θ) x (realSignal θ i x)

def boundaryMesh (θ : ℝ) (i : Cell) (x : ℝ) :=
  shortRow false (gridFit θ) x (realSignal θ i x)

def edgeGap (f : ℝ → Cell → ℝ → ℝ) (θ : ℝ) (k : Fin 11) :=
  f θ (leftCell k) (phaseCut θ (free k)) - f θ (rightCell k) (phaseCut θ (free k))

def meshJump (θ : ℝ) :=
  ∑ k : Fin 11, sourcePdf (phaseCut θ (free k)) * edgeGap boundaryMesh θ k ^ 2

theorem boundary_cost (ht : |θ-phase| ≤ 0.004) (i : Cell) (x : ℝ) :
    trialCost classical θ (refcut θ) 0 i x = boundaryActual θ i x := by
  have hz : moved θ (refcut θ) 0 = refcut θ := by funext j; simp [moved]
  have he : receiverAt classical θ (refcut θ) 0 = fitted0 θ := by
    rw [receiverAt,hz]
    exact actual_fitted ht
  rw [trialCost,signalAt,zero_mul,add_zero,Inward.Reach.Joint.local_eq,he]
  rfl

theorem gap_actual (ht : |θ-phase| ≤ 0.004) (k : Fin 11) :
    difference classical θ (refcut θ) 0 k = edgeGap boundaryActual θ k := by
  have hz : moved θ (refcut θ) 0 = refcut θ := by funext j; simp [moved]
  simp only [difference,hz,boundary_cost ht]
  rw [edgeGap,Inward.Reach.Joint.cuts_eq]

theorem boundary_cap (ht : |θ-phase| ≤ 0.004) (i : Cell)
    (he : x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) :
    |boundaryActual θ i x| ≤ 9700 ∧ |boundaryMesh θ i x| ≤ 10000 := by
  have hm := (wide_near_node ht i he).1
  have hu := wide_cell_signal ht hm
  have hx := (wide_cell_radius ht hm).le
  exact ⟨real_row_range (wide_fitted_range ht) hu hx false,
    (short_range (measurable_grid θ) (wide_grid_fit_range ht) hu hx false).le.trans (by norm_num)⟩

theorem square_gap_error (ht : |θ-phase| ≤ 0.004) (k : Fin 11) :
    |sourcePdf (phaseCut θ (free k))*edgeGap boundaryMesh θ k^2-
      sourcePdf (phaseCut θ (free k))*edgeGap boundaryActual θ k^2| ≤ 2.27e-35 := by
  let x := phaseCut θ (free k)
  have hl : x = phaseCut θ (leftCell k).castSucc ∨ x = phaseCut θ (leftCell k).succ :=
    Or.inr (congrArg (phaseCut θ) (at_cut k).1.symm)
  have hr : x = phaseCut θ (rightCell k).castSucc ∨ x = phaseCut θ (rightCell k).succ :=
    Or.inl (congrArg (phaseCut θ) (at_cut k).2.symm)
  obtain ⟨h₁,h₂⟩ := boundary_cap ht _ hl
  obtain ⟨h₃,h₄⟩ := boundary_cap ht _ hr
  have hsum : |edgeGap boundaryMesh θ k + edgeGap boundaryActual θ k| ≤ 39400 :=
    (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h₂ h₄))
      ((abs_sub _ _).trans (add_le_add h₁ h₃))).trans (by norm_num))
  have hd : sourcePdf x*|edgeGap boundaryMesh θ k-edgeGap boundaryActual θ k| ≤ 576/10^42 := by
    rw [abs_sub_comm,edgeGap,edgeGap,sub_sub_sub_comm]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (sourcePdf_pos x).le).trans ?_
    rw [mul_add]
    exact (add_le_add (wide_cut_row_error ht _ hl)
      (wide_cut_row_error ht _ hr)).trans (by norm_num)
  rw [←mul_sub,sq_sub_sq,mul_comm (edgeGap boundaryMesh θ k+edgeGap boundaryActual θ k),
    ←mul_assoc,abs_mul,abs_mul,abs_of_pos (sourcePdf_pos _)]
  exact (mul_le_mul hd hsum (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem mesh_jump_error (ht : |θ-phase| ≤ 0.004) :
    |meshJump θ-jumpEnergy classical θ| < 2.5e-34 := by
  have he : jumpEnergy classical θ =
      ∑ k : Fin 11, sourcePdf (phaseCut θ (free k)) * edgeGap boundaryActual θ k ^ 2 := by
    unfold jumpEnergy Weighted.normSq
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gap_actual ht,nodal,Inward.Reach.Joint.cuts_eq,Inward.Reach.density_same]
  rw [he,meshJump,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  exact (Finset.sum_le_sum (fun k _ => square_gap_error ht k)).trans_lt (by norm_num)

theorem mesh_jump_transfer
    (h : ∀ j : ℕ, j ≤ 70 → meshJump (phasePoint (node 70 j)) ≤ 1.5e-31-2.5e-34) :
    ∀ j : ℕ, j ≤ 70 → jumpEnergy classical (phasePoint (node 70 j)) ≤ 1.5e-31 := by
  intro j hj
  have ht : |phasePoint (node 70 j)-phase| ≤ 0.004 := by
    rw [phasePoint,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.004)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  linarith only [(abs_lt.mp (mesh_jump_error ht)).1,h j hj]

structure MeshRows : Prop where
  energy : ∀ j : ℕ, j ≤ 70 → meshEnergy (phasePoint (node 70 j)) ≤ 3e-30-1e-33
  jumps : ∀ j : ℕ, j ≤ 70 → meshJump (phasePoint (node 70 j)) ≤ 1.5e-31-2.5e-34
  strips : ∀ i : Cell, ∀ k : ℕ, k ≤ 24 → ∀ j : ℕ, j ≤ 70 →
    |onCell classical i (phasePoint (node 70 j)) (node 24 k)| ≤ 1.2e-12

theorem MeshRows.physical (h : MeshRows) : PhysicalNodes classical :=
  ⟨mesh_energy_transfer h.energy,mesh_jump_transfer h.jumps,h.strips⟩

theorem nominal_from_mesh (ha : PhaseApproximations classical) (h : MeshRows)
    (ht : |θ-phase| ≤ 0.002) : NominalTests classical θ :=
  nominal_from_nodes ha h.physical ht (full_cell_error classical (ht.trans (by norm_num)))

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid Outer.Rows.Thirteen
open Joint.Transfer23 InlineTransfer Rebase
open V13.FixedPath SplitTotals
open InnerPaper.Near Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Phase.Hessian Phase.Hessian.Tight
set_option maxRecDepth 36000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false


end Wits.Gaussian.V14.Inward.Jumps
end
