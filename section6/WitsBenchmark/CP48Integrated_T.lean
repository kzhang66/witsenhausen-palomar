/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP48Projection
public import WitsBenchmark.BWCP48WideOne
public import WitsBenchmark.BWCP48WideZero3

@[expose] public section

-- V14NewActionsIncData f67665ebb10b1aee7cc4823e33234d254ae7eb57a255c45f8bce81367f532be9
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Packet
open Remote Reference Parameters Trace InlineTransfer
set_option maxHeartbeats 12000000
set_option maxRecDepth 36000
set_option Elab.async false

/- Reuse V14IncumbentMovement/Sixth/Fifth, Signs, Ends, and Outer.
   The new suffix estimate is uniform in t. In particular it does not
   use the lower endpoint bound that requires an incumbent proof. -/

section
variable {t w c a b : ℝ}

def allowance (c a : ℝ) := (a+0.31)*Real.exp (c*a)

theorem allowance_min (hc : 0 ≤ c) (ha : 0 ≤ a) : a+0.31 ≤ allowance c a :=
  le_mul_of_one_le_right (by linarith only [ha]) (Real.one_le_exp_iff.mpr (mul_nonneg hc ha))

theorem movement_hi (ht : t ∈ Icc (-0.61) c) (hc : 0 ≤ c) (ha : 0 ≤ a) (hw : w ≤ a) :
    N w t ≤ t+allowance c a*t^2 := by
  unfold N A
  rcases le_total t 0 with hh|hh
  · have hi := Real.add_one_le_exp (w*t-t^2/2)
    have he : 1+(a+0.31)*t ≤ Real.exp (w*t-t^2/2) := by
      linarith only [hi,hh,mul_le_mul_of_nonpos_right hw hh,
        mul_le_mul_of_nonpos_right ht.1 hh]
    have hu := mul_le_mul_of_nonneg_right (allowance_min hc ha) (sq_nonneg t)
    linarith only [hu,mul_le_mul_of_nonpos_left he hh]
  have ht' : w*t-t^2/2 ≤ a*t := by
    linarith only [mul_le_mul_of_nonneg_right hw hh,sq_nonneg t]
  have hm : Real.exp (w*t-t^2/2) ≤ Real.exp (c*a) :=
    Real.exp_le_exp.mpr (ht'.trans (by linarith only [mul_le_mul_of_nonneg_left ht.2 ha]))
  have hi := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(w*t-t^2/2)))
    (Real.exp_pos (w*t-t^2/2)).le
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at hi
  have he : Real.exp (w*t-t^2/2) ≤ 1+Real.exp (c*a)*(a*t) := by
    linarith only [hi,mul_le_mul_of_nonneg_left ht' (Real.exp_pos (w*t-t^2/2)).le,
      mul_le_mul_of_nonneg_right hm (mul_nonneg ha hh)]
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_left he hh,
    mul_nonneg (Real.exp_pos (c*a)).le (sq_nonneg t)]

theorem movement_lo (ht : t ∈ Icc (-c) 0.61) (hc : 0 ≤ c) (hb : 0 ≤ b) (hw : -w ≤ b) :
    t-allowance c b*t^2 ≤ N w t := by
  have he := movement_hi (t:=-t) ⟨neg_le_neg ht.2,neg_le.mp ht.1⟩ hc hb hw
  unfold N A at he ⊢
  rw [neg_mul_neg,neg_sq] at he
  linarith only [he]

theorem movement_fifth (ht : t ≤ 0.61) (hw : 0.31 ≤ w) : t ≤ N w t := by
  unfold N A
  have hh : 0 ≤ w-t/2 := by linarith only [ht,hw]
  rcases le_total t 0 with h|h
  · have he : Real.exp (w*t-t^2/2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith only [mul_nonpos_of_nonneg_of_nonpos hh h])
    linarith only [mul_le_mul_of_nonpos_left he h]
  exact le_mul_of_one_le_right h
    (Real.one_le_exp_iff.mpr (by linarith only [mul_nonneg hh h]))

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {T : ℝ → ℝ} {μ l u v : ℝ}

theorem Moment.lower (h : Moment ν T μ l u v) (w : ℝ) :
    1-v/2 ≤ ∫ x, A w (T x-μ) ∂ν := by
  have hi := h.int (f:=fun t => 1+w*t) (by fun_prop)
  have hj := h.int (f:=fun t => t^2) (by fun_prop)
  refine le_trans (b:=∫ x, 1+w*(T x-μ)-((T x-μ)^2)/2 ∂ν) ?_ ?_
  · rw [integral_sub hi (hj.div_const _),integral_div,h.affine]
    exact sub_le_sub le_rfl (div_le_div_of_nonneg_right h.variance (by norm_num))
  refine integral_mono (hi.sub (hj.div_const _)) (h.A_int w) ?_
  intro x
  change 1+w*(T x-μ)-(T x-μ)^2/2 ≤ A w (T x-μ)
  unfold A
  linarith only [Real.add_one_le_exp (w*(T x-μ)-(T x-μ)^2/2)]

theorem Moment.first_upper (h : Moment ν T μ l u v) (hl : -0.61 ≤ l)
    (hu : u ≤ c) (hc : 0 ≤ c) (ha : 0 ≤ a) (hw : w ≤ a) :
    (∫ x, N w (T x-μ) ∂ν) ≤ allowance c a*v := by
  have hi := h.int (f:=fun t => t) continuous_id'
  have hj := h.int (f:=fun t => t^2) (by fun_prop)
  have hp : 0 ≤ allowance c a := le_trans (by linarith only [ha]) (allowance_min hc ha)
  refine le_trans (b:=∫ x, T x-μ+allowance c a*(T x-μ)^2 ∂ν) ?_ ?_
  · refine integral_mono_ae (h.N_int w) (hi.add (hj.const_mul _)) ?_
    filter_upwards [h.support] with x hx using movement_hi (Icc_subset_Icc hl hu hx) hc ha hw
  rw [integral_add hi (hj.const_mul _),integral_const_mul,h.mean,zero_add]
  exact mul_le_mul_of_nonneg_left h.variance hp

theorem Moment.first_lower (h : Moment ν T μ l u v) (hl : -c ≤ l)
    (hu : u ≤ 0.61) (hc : 0 ≤ c) (hb : 0 ≤ b) (hw : -w ≤ b) :
    -(allowance c b*v) ≤ ∫ x, N w (T x-μ) ∂ν := by
  have hi := h.int (f:=fun t => t) continuous_id'
  have hj := h.int (f:=fun t => t^2) (by fun_prop)
  have hp : 0 ≤ allowance c b := le_trans (by linarith only [hb]) (allowance_min hc hb)
  refine le_trans (b:=∫ x, T x-μ-allowance c b*(T x-μ)^2 ∂ν) ?_ ?_
  · rw [integral_sub hi (hj.const_mul _),integral_const_mul,h.mean,zero_sub]
    exact neg_le_neg (mul_le_mul_of_nonneg_left h.variance hp)
  refine integral_mono_ae (hi.sub (hj.const_mul _)) (h.N_int w) ?_
  filter_upwards [h.support] with x hx using movement_lo (Icc_subset_Icc hl hu hx) hc hb hw

theorem Moment.fifth_pos (h : Moment ν T μ l u v) (hu : u ≤ 0.61) (hw : 0.31 ≤ w) :
    0 ≤ ∫ x, N w (T x-μ) ∂ν := by
  apply h.mean.symm.trans_le
  refine integral_mono_ae (h.int (f:=fun t => t) continuous_id') (h.N_int w) ?_
  filter_upwards [h.support] with x hx using movement_fifth (hx.2.trans hu) hw


end

section
variable {T : ℝ → ℝ} {μ y r : ℝ} {S : Set ℝ}

def P₆ (μ y : ℝ) := 3.378e-16 * W y μ * 0.999654
def Hlo (μ y : ℝ) := μ-allowance 0.128 (max (-(y-μ)) 0)*0.000692/0.999654
def Hhi (μ y : ℝ) := μ+allowance 0.601 (max (y-μ) 0)*0.000692/0.999654

def charge (T : ℝ → ℝ) (S : Set ℝ) (y r : ℝ) :=
  ∫ x in S, (r-T x)*W y (T x) ∂classical.source

theorem amplify {a g : ℝ} (ha : 0.999654 ≤ a) (hg : 0 ≤ g) :
    g*0.000692 ≤ g*0.000692/0.999654*a := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left ha hg]

theorem Moment.sixth_charge (h : Moment (Envelope.group S) T μ (-0.128) 0.6007 0.000692)
    (hs : 3.378e-16 ≤ classical.source.real S) (y r : ℝ) :
    (r ≤ Hlo μ y → charge T S y r ≤ (r-Hlo μ y)*P₆ μ y) ∧
    (Hhi μ y ≤ r → (r-Hhi μ y)*P₆ μ y ≤ charge T S y r) := by
  have hS : classical.source S ≠ 0 := by
    intro he
    rw [Measure.real,he,ENNReal.toReal_zero] at hs
    norm_num at hs
  letI : IsProbabilityMeasure (Envelope.group S) := cond_isProbabilityMeasure hS
  let a := ∫ x, A (y-μ) (T x-μ) ∂Envelope.group S
  let b := ∫ x, N (y-μ) (T x-μ) ∂Envelope.group S
  let p := classical.source.real S * W y μ
  have hp : 0 ≤ p := mul_nonneg measureReal_nonneg (Wpos _ _).le
  have ha : 0.999654 ≤ a := le_trans (by norm_num) (h.lower (y-μ))
  have hm : P₆ μ y ≤ p*a := mul_le_mul
    (mul_le_mul_of_nonneg_right hs (Wpos _ _).le) ha (by norm_num) hp
  rw [charge,h.set_query hS]
  change (r ≤ Hlo μ y → p*((r-μ)*a-b) ≤ _) ∧ (Hhi μ y ≤ r → _ ≤ p*((r-μ)*a-b))
  constructor
  · intro hr
    have h₀ := h.first_lower (c:=0.128) (w:=y-μ) le_rfl (by norm_num) (by norm_num)
      (le_max_right _ 0) (le_max_left _ _)
    change -(allowance 0.128 (max (-(y-μ)) 0)*0.000692) ≤ b at h₀
    have hk : 0 ≤ allowance 0.128 (max (-(y-μ)) 0) :=
      le_trans (by linarith only [le_max_right (-(y-μ)) (0:ℝ)])
        (allowance_min (by norm_num) (le_max_right _ _))
    refine le_trans ?_ (mul_le_mul_of_nonpos_left hm (sub_nonpos.mpr hr))
    rw [mul_left_comm (r-Hlo μ y)]
    apply mul_le_mul_of_nonneg_left _ hp
    unfold Hlo
    linarith only [h₀,amplify ha hk]
  intro hr
  have h₀ := h.first_upper (c:=0.601) (w:=y-μ) (by norm_num) (by norm_num) (by norm_num)
    (le_max_right _ 0) (le_max_left _ _)
  change b ≤ allowance 0.601 (max (y-μ) 0)*0.000692 at h₀
  have hk : 0 ≤ allowance 0.601 (max (y-μ) 0) :=
    le_trans (by linarith only [le_max_right (y-μ) (0:ℝ)])
      (allowance_min (by norm_num) (le_max_right _ _))
  refine le_trans (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hr)) ?_
  rw [mul_left_comm (r-Hhi μ y)]
  apply mul_le_mul_of_nonneg_left _ hp
  unfold Hhi
  linarith only [h₀,amplify ha hk]


end

section
variable {T : ℝ → ℝ} {μ y r : ℝ} {S : Set ℝ}

def P₅ (μ y : ℝ) := 8.06e-11 * W y μ * (1+rate 0.601 (y-μ)*0.000480)

theorem Moment.fifth_charge (h : Moment (Envelope.group S) T μ (-0.601) 0.601 0.000480)
    (hμ : μ ∈ Icc (35.899665:ℝ) 35.899841)
    (hs : classical.source.real S ∈ Icc (8e-11:ℝ) 8.06e-11)
    (hy : 37.864 ≤ y) (hr : 35.899 ≤ r) :
    charge T S y r + 7e-17*W y 35.899 ≤ (r-35.899)*P₅ μ y := by
  have hS : classical.source S ≠ 0 := by
    intro he
    have hh := hs.1
    rw [Measure.real,he,ENNReal.toReal_zero] at hh
    norm_num at hh
  letI : IsProbabilityMeasure (Envelope.group S) := cond_isProbabilityMeasure hS
  let a := ∫ x, A (y-μ) (T x-μ) ∂Envelope.group S
  let b := ∫ x, N (y-μ) (T x-μ) ∂Envelope.group S
  let p := classical.source.real S * W y μ
  have hp : 0 ≤ p := mul_nonneg measureReal_nonneg (Wpos _ _).le
  have ha : 0.99976 ≤ a := le_trans (by norm_num) (h.lower (y-μ))
  have hb : 0 ≤ b := h.fifth_pos (by norm_num) (by linarith only [hμ.2,hy])
  have hw : W y 35.899 ≤ W y μ := by
    apply Real.exp_le_exp.mpr
    have hh := pow_le_pow_left₀ (show 0 ≤ y-μ by linarith only [hy,hμ.2])
      (show y-μ ≤ y-35.899 by linarith only [hμ.1]) 2
    linarith only [hh]
  have hl : 7e-11*W y 35.899 ≤ p*a := by
    have hh : 8e-11*W y 35.899 ≤ p := mul_le_mul hs.1 hw (Wpos _ _).le measureReal_nonneg
    linarith only [mul_le_mul hh ha (by norm_num) hp,Wpos y 35.899]
  have hu : p*a ≤ P₅ μ y := by
    have hh : p ≤ 8.06e-11 * W y μ := mul_le_mul_of_nonneg_right hs.2 (Wpos _ _).le
    exact mul_le_mul hh (h.ceiling le_rfl (by norm_num) (by linarith only [hy,hμ.2]))
      (by linarith only [ha]) (mul_nonneg (by norm_num) (Wpos _ _).le)
  have he : 7e-17 * W y 35.899 ≤ (μ-35.899)*(p*a) := by
    have hh := mul_le_mul (sub_le_sub_right hμ.1 35.899) hl
      (mul_nonneg (by norm_num) (Wpos _ _).le) (by linarith only [hμ.1])
    linarith only [hh,Wpos y 35.899]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hr))
  rw [charge,h.set_query hS]
  change p*((r-μ)*a-b)+_ ≤ _
  linarith only [he,mul_nonneg hp hb]


end

section
variable {T : ℝ → ℝ} {p : ℕ → ℝ} {n : ℕ} {m : ℕ → ℝ}

def query (T : ℝ → ℝ) (y r : ℝ) :=
  ∫ x, (r-T x) * W y (T x) ∂classical.source

theorem response (hm : Measurable T) (y r : ℝ) :
    query T y r = (r-classical.fit T y)*Z (classical.source.map T) y := by
  have he := (term_formula (μ:=classical.source) hm y 0 (y-r)).2
  have hw : W 0 0 = 1 := by norm_num [W]
  simp only [term,hw,div_one,add_zero,sub_sub_cancel] at he
  exact he

theorem signs (hm : Measurable T) (y r : ℝ) :
    (query T y r ≤ 0 ↔ r ≤ classical.fit T y) ∧
    (0 ≤ query T y r ↔ classical.fit T y ≤ r) := by
  letI : IsProbabilityMeasure (classical.source.map T) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hp := Zpos (classical.source.map T) y
  rw [response hm]
  refine ⟨?_,
    (mul_nonneg_iff_of_pos_right hp).trans sub_nonneg⟩
  constructor
  · intro h
    by_contra! h1
    exact not_le_of_gt (mul_pos (sub_pos.mpr h1) hp) h
  intro h
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hp.le


end

section
variable {t y r : ℝ}
theorem early_kernel (ht : t ≤ 28.5) (hy : 37.864 ≤ y) (hr : r ≤ 44.621) :
    (r-t)*W y t ≤ 17*W y 28.5 := by
  have hs : 0 ≤ 28.5-t := sub_nonneg.mpr ht
  have h₁ : 28.5-t ≤ -((28.5-y)^2)/2 - (-((t-y)^2)/2) := by
    linarith only [sq_nonneg (28.5-t),mul_nonneg (show 0 ≤ y-29.5 by linarith only [hy]) hs]
  have hh := Real.add_one_le_exp (-((28.5-y)^2)/2 - (-((t-y)^2)/2))
  have he : r-t ≤ 17*Real.exp (-((28.5-y)^2)/2 - (-((t-y)^2)/2)) := by
    linarith only [hh,h₁,hr,ht]
  refine (mul_le_mul_of_nonneg_right he (Wpos _ _).le).trans_eq ?_
  rw [W,W,mul_assoc,←Real.exp_add,sub_add_cancel]

theorem early_debit (hy : 37.864 ≤ y) :
    17*W y 28.5 ≤ 7e-17 * W y 35.899 := by
  have hh : -((28.5-y)^2)/2 + 41 ≤ -((35.899-y)^2)/2 := by linarith only [hy]
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (show 2.7 ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) 41
  rw [←Real.exp_nat_mul] at he
  norm_num at he
  have hd : (17:ℝ) ≤ 7e-17 * Real.exp 41 := by linarith only [he]
  refine (mul_le_mul_of_nonneg_right hd (Wpos _ _).le).trans ?_
  rw [W,W,mul_assoc,←Real.exp_add,add_comm (41:ℝ)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) (by norm_num)


end

section
variable {T : ℝ → ℝ} {y r a c b : ℝ} {S : Set ℝ}

theorem query_int (hm : Measurable T) (y r : ℝ) :
    Integrable (fun x => (r-T x)*W y (T x)) classical.source := by
  have he := (term_formula (μ:=classical.source) hm y 0 (y-r)).1
  have hw : W 0 0 = 1 := by norm_num [W]
  simp only [term,hw,div_one,add_zero,sub_sub_cancel] at he
  exact he

theorem charge_split (hm : Measurable T) (ha : a ≤ c) (hc : c ≤ b) (y r : ℝ) :
    query T y r = charge T (Iio a) y r + (charge T (Ico a c) y r +
      (charge T (Ico c b) y r + charge T (Ici b) y r)) := by
  have hi := query_int hm y r
  have hd (x z : ℝ) : Disjoint (Ico x z) (Ici z) :=
    disjoint_left.mpr fun _ h₁ h₂ => not_le.mpr h₁.2 h₂
  unfold query charge
  rw [← integral_add_compl (measurableSet_Iio (a:=a)) hi,compl_Iio,
    ← Ico_union_Ici_eq_Ici ha,setIntegral_union (hd a c) measurableSet_Ici hi.integrableOn hi.integrableOn,
    ← Ico_union_Ici_eq_Ici hc,setIntegral_union (hd c _) measurableSet_Ici hi.integrableOn hi.integrableOn]

theorem charge_early (hm : Measurable T) (he : ∀ x < a, T x ≤ 28.5)
    (hy : 37.864 ≤ y) (hr : r ≤ 44.621) :
    charge T (Iio a) y r ≤ 7e-17 * W y 35.899 := by
  have h₀ : charge T (Iio a) y r ≤ ∫ _x in Iio a, 7e-17 * W y 35.899 ∂classical.source := by
    exact setIntegral_mono_on (query_int hm y r).integrableOn (integrable_const _) measurableSet_Iio
      fun x hx => (early_kernel (he x hx) hy hr).trans (early_debit hy)
  rw [setIntegral_const,smul_eq_mul] at h₀
  have hh : classical.source.real (Iio a) ≤ 1 := by
    simpa only [probReal_univ] using
      (measureReal_mono (μ:=classical.source) (subset_univ (Iio a)))
  exact h₀.trans (mul_le_of_le_one_left (mul_nonneg (by norm_num) (Wpos _ _).le) hh)

theorem suffix_uniform {t : ℝ} (hy : y ≤ 51.864) (hr : 44.864 ≤ r) :
    (t-r)*W y t ≤ 8 := by
  have hh : t-r ≤ 8*Real.exp ((t-y)^2/2) := by
    linarith only [hy,hr,sq_nonneg (2*(t-y)-0.25),Real.add_one_le_exp ((t-y)^2/2)]
  refine (mul_le_mul_of_nonneg_right hh (Wpos _ _).le).trans_eq ?_
  rw [W,mul_assoc,←Real.exp_add,show (t-y)^2/2 + -((t-y)^2)/2 = 0 by ring,
    Real.exp_zero,mul_one]

theorem charge_tail (hm : Measurable T) (hb : 48.5 ≤ b) (hy : y ≤ 51.864) (hr : 44.864 ≤ r) :
    -(1.52e-22 * 8) ≤ charge T (Ici b) y r := by
  have h₀ : (∫ _x in Ici (b:ℝ), -(8:ℝ) ∂classical.source) ≤
      charge T (Ici b) y r := by
    apply setIntegral_mono_on (integrable_const _) (query_int hm y r).integrableOn measurableSet_Ici
    intro x _
    linarith only [suffix_uniform (t:=T x) hy hr]
  rw [setIntegral_const,smul_eq_mul,mul_neg] at h₀
  have h₁ : classical.source.real (Ici b) ≤ 1.52e-22 :=
    (measureReal_mono (Ici_subset_Ici.mpr hb)).trans Reach.Joint.Transfer23.cutoff_tail
  exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right h₁ (by norm_num))) h₀

theorem charge_nonneg (hs : MeasurableSet S) (hr : ∀ x ∈ S, T x ≤ r) (y : ℝ) :
    0 ≤ charge T S y r :=
  setIntegral_nonneg hs (fun x hx => mul_nonneg (sub_nonneg.mpr (hr x hx)) (Wpos _ _).le)

theorem charge_suffix (hr : ∀ᵐ x ∂classical.source, b < x → r ≤ T x) (y : ℝ) :
    charge T (Ici b) y r ≤ 0 := by
  letI : NullSingletonClass classical.source := ⟨fun z => gaussianReal_absolutelyContinuous 0
    classical.Vpos (measure_singleton z)⟩
  rw [charge,integral_Ici_eq_integral_Ioi]
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae hr] with x hx h
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h hx)) (Wpos _ _).le

theorem charge_nonpos (hs : MeasurableSet S) (hr : ∀ x ∈ S, r ≤ T x) (y : ℝ) :
    charge T S y r ≤ 0 := by
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hr x hx)) (Wpos _ _).le


end

end Wits.Gaussian.V14.Inward.Jumps.Packet

end
end

-- V14NewActionsTransfer f5e7f7abd7c8a30ee77f65e1a068539e708b161bee64b5d4b7b2986dc330ce09
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Packet
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid
open Joint.Transfer23 Joint.Transfer23.Nominal InlineTransfer Rebase
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
set_option Elab.async false
variable {T U : ℝ → ℝ} {θ q w r v : ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}

theorem segment_eq {A B : ℝ → ℝ} (he : A =ᵐ[classical.source] B) (a b : ℝ) :
    meanOf (segment a b) A = meanOf (segment a b) B ∧
    varOf (segment a b) A = varOf (segment a b) B := by
  have hu : A =ᵐ[segment a b] B := (show ∀ᵐ x ∂classical.source, A x = B x from he).filter_mono
    (show segment a b ≪ classical.source from cond_absolutelyContinuous).ae_le
  have hm : meanOf (segment a b) A = meanOf (segment a b) B := integral_congr_ae hu
  refine ⟨hm,?_⟩
  rw [varOf,varOf,hm]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  rw [hx]

def PacketInputs (U : ℝ → ℝ) (c : Fin 14 → ℝ) (s : Bool) (r : ℝ) : Prop :=
  let ν₅ := segment (previous s c) (Outer.Debit.position s c)
  let ν₆ := segment (Outer.Debit.position s c) r
  meanOf ν₅ U ∈ Icc (35.899665:ℝ) 35.899841 ∧ varOf ν₅ U ≤ 0.000480 ∧
  meanOf ν₆ U ∈ Icc (44.599316:ℝ) 44.617993 ∧ varOf ν₆ U ≤ 0.000692

theorem packet_inputs (ht : T ∈ classical.canonical) (ha : Compared T θ c u) (s : Bool)
    (he : orient s T =ᵐ[classical.source] U) (hr : r ∈ Icc (48.5:ℝ) 49.4)
    (hp : ∀ x ∈ Ioo (Outer.Debit.position s c) r, orient s T x ∈ Icc (u s) (u s+0.50)) :
    PacketInputs U c s r := by
  obtain ⟨h₁,h₂⟩ := segment_eq he (previous s c) (Outer.Debit.position s c)
  obtain ⟨h₃,h₄⟩ := segment_eq he (Outer.Debit.position s c) r
  dsimp only [PacketInputs]
  rw [←h₁,←h₂,←h₃,←h₄]
  have h₅ := ha.packet_five ht s
  refine ⟨h₅.1,h₅.2,ha.packet_six ht s hr ?_⟩
  intro x hx
  have h := hp x ⟨by linarith only [(ha.geography s).2.2.2.2,hx.1],hx.2⟩
  have hu := (ha.ends s).2
  exact ⟨hu.1.trans h.1,by linarith only [h.2,hu.2]⟩


theorem early_transfer (ht : T ∈ classical.canonical) (a : Compared T θ c u)
    (s : Bool) (hu : U ∈ classical.canonical) (he : orient s T =ᵐ[classical.source] U)
    (x : ℝ) (hx : x < Outer.Debit.position s c) : U x ≤ 36.5 := by
  let p := Outer.Debit.position s c
  have hb : BddAbove (orient s T '' Iio p) := by
    refine ⟨orient s T p,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact side_mono ht s (le_of_lt hy)
  apply le_of_not_gt
  intro h
  have hbad : Ioo x p ⊆ {y | ¬ orient s T y = U y} := by
    intro y hy h'
    have ha : orient s T y ≤ leftSignal (orient s T) p :=
      le_csSup hb (mem_image_of_mem _ (show y ∈ Iio p from hy.2))
    have hn := (mono_choice classical.Kpos (Remote.canonical_policy hu).opt) hy.1.le
    exact not_le_of_gt h (hn.trans (h'.symm.le.trans (ha.trans (a.sixth_trace ht s))))
  have hm : classical.source (Ioo x p) = 0 := measure_mono_null hbad (ae_iff.mp he)
  have hv := gaussianReal_absolutelyContinuous' 0 classical.Vpos hm
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hv
  exact not_le_of_gt (sub_pos.mpr hx) hv

structure Data (U : ℝ → ℝ) (q : ℝ) : Prop where
  cut : q ∈ Icc (40.34:ℝ) 40.40
  early : ∀ x < q, U x ≤ 36.5
  box : ∀ x ∈ Ioo q 49.4, U x ∈ Icc (44.49:ℝ) 45.16
  mass : 3.378e-16 ≤ classical.source.real (Ico q 49.4)
  mean : meanOf (segment q 49.4) U ∈ Icc (44.599316:ℝ) 44.617993
  variance : varOf (segment q 49.4) U ≤ 0.000692

theorem transfer (ht : T ∈ classical.canonical) (a : LocalData T θ c u)
    (s : Bool) (hu : U ∈ classical.canonical) (he : orient s T =ᵐ[classical.source] U)
    (hs : Start U (Outer.Debit.position s c) (u s))
    (e : ClosedExit U (classical.fit U) (Outer.Debit.position s c) (u s) 49.4 (U 49.4)) :
    Data U (Outer.Debit.position s c) := by
  have hg := pre_exit ht a.start a.regular
  have hp := packet_inputs ht hg s he e.where_at (outer_band ht a s).band
  refine ⟨hs.near,early_transfer ht hg s hu he,?_,(hg.packet_masses s e.where_at.1).2,
    hp.2.2.1,hp.2.2.2⟩
  intro x hx
  exact Icc_subset_Icc hs.anchor.1 (by linarith only [hs.anchor.2]) (e.before x hx)

theorem Data.positive (d : Data U q) : Positive q 49.4 := lt_of_lt_of_le (by norm_num) d.mass

theorem Data.signal (d : Data U q) (hu : U ∈ classical.canonical) :
    MemLp U 2 (segment q 49.4) := d.positive.signal hu true

theorem Data.prefix (d : Data U q) (hu : U ∈ classical.canonical)
    (hv : v ∈ Icc (53.55:ℝ) 54.15) : PrefixCharge U v := by
  letI : NullSingletonClass classical.source := ⟨fun z => gaussianReal_absolutelyContinuous 0
    classical.Vpos (measure_singleton z)⟩
  have hi := (term_formula (μ:=classical.source) hu.1.sig v (-1.5) 0).1
  have h₀ : (∫ x in Iio q, term v (-1.5) 0 (U x) ∂classical.source) ≤
      ∫ _x in Iio q, (1e-49:ℝ) ∂classical.source := by
    apply setIntegral_mono_on hi.integrableOn (integrable_const _) measurableSet_Iio
    intro x hx
    exact earlier_term (by linarith only [hv.1,d.early x hx])
  rw [setIntegral_const,smul_eq_mul] at h₀
  have hm : classical.source.real (Iio q) ≤ 1 := by
    simpa only [probReal_univ] using
      (measureReal_mono (μ:=classical.source) (subset_univ (Iio q)))
  have h₁ := segment_price hv d.positive (d.signal hu) d.box
    (Icc_subset_Icc (by norm_num) (by norm_num) d.mean) (d.variance.trans (by norm_num))
  have hd : Disjoint (Iio q) (Ico q 49.4) := disjoint_left.mpr fun _ hx hy => not_le.mpr hx hy.1
  have ha : Iio (49.4:ℝ) = Iio q ∪ Ico q 49.4 := by
    ext x
    simp only [mem_Iio,mem_Ico,mem_union]
    constructor
    · intro hx
      exact (lt_or_ge x q).imp_right fun g => ⟨g,hx⟩
    rintro (h|h)
    · linarith only [h,d.cut.2]
    exact h.2
  rw [integral_Ioc_eq_integral_Ioo] at h₁
  rw [PrefixCharge,ha,setIntegral_union hd measurableSet_Ico hi.integrableOn hi.integrableOn,
    ←setIntegral_congr_set (Ioo_ae_eq_Ico (μ:=classical.source))]
  linarith only [h₀,hm,h₁,packet_mass_coarse d.cut.1,suffix_floor]

end Wits.Gaussian.V14.Inward.Jumps.Packet

end
end

-- V14NewActionsIncPrice d738d41f7030b09e189fad4090e7f13d538a733d71667ebe21232a82a82d7fc3
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Packet
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid
open Joint.Transfer23 Joint.Transfer23.Nominal InlineTransfer Rebase
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
set_option Elab.async false
variable {T U : ℝ → ℝ} {θ p q b w r v μ ν y : ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}

theorem fifth_spread (ht : T ∈ classical.canonical) (a : Compared T θ c u)
    (s : Bool) (x y : ℝ)
    (hx : x ∈ Ioo (previous s c) (Outer.Debit.position s c))
    (hy : y ∈ Ioo (previous s c) (Outer.Debit.position s c)) :
    |orient s T x - orient s T y| < 0.42 := by
  cases s
  · change x ∈ Ioo (-c 2) (-c 1) at hx
    change y ∈ Ioo (-c 2) (-c 1) at hy
    have hh := (a.interior ht 1 (by unfold Reach.Inner;decide) (-x)
      ⟨by change c 1 < -x;linarith only [hx.2],by change -x < c 2;linarith only [hx.1]⟩).2
      (-y) ⟨by change c 1 < -y;linarith only [hy.2],by change -y < c 2;linarith only [hy.1]⟩
    change |-T (-x)- -T (-y)| < _
    rwa [neg_sub_neg,abs_sub_comm]
  exact (a.interior ht 11 (by unfold Reach.Inner;decide) x hx).2 y hy

theorem local_moment (hu : U ∈ classical.canonical) (hp : Positive p q)
    (hv : varOf (segment p q) U ≤ 0.000480)
    (hs : ∀ x ∈ Ioo p q, ∀ y ∈ Ioo p q, |T x - T y| < 0.42)
    (he : T =ᵐ[classical.source] U) :
    Moment (Envelope.group (Ico p q)) U (meanOf (segment p q) U) (-0.601) 0.601 0.000480 := by
  letI : NullSingletonClass classical.source := ⟨fun z => gaussianReal_absolutelyContinuous 0
    classical.Vpos (measure_singleton z)⟩
  have hg : Envelope.group (Ico p q) = segment p q := by
    have h : Ioo p q =ᵐ[classical.source] Ico p q := Ioo_ae_eq_Ico
    rw [Envelope.group,Joint.Transfer23.segment,ProbabilityTheory.cond,ProbabilityTheory.cond,
        measure_congr h,Measure.restrict_congr_set h]
  rw [hg]
  haveI := hp.prob
  have hi : Integrable U (segment p q) := (hp.signal hu true).integrable (by norm_num)
  refine ⟨hu.1.sig,?_,?_,hv⟩
  · have ha : T =ᵐ[segment p q] U := (show ∀ᵐ x ∂classical.source, T x = U x from he).filter_mono
      (show segment p q ≪ classical.source from cond_absolutelyContinuous).ae_le
    have hb : ∀ᵐ x ∂segment p q, x ∈ Ioo p q := ae_cond_mem measurableSet_Ioo
    filter_upwards [ha,hb] with x hx hx'
    have hh : ∀ᵐ z ∂segment p q, U x - 0.601 ≤ U z ∧ U z ≤ U x + 0.601 := by
      filter_upwards [ha,hb] with z hz hz'
      rw [←hx,←hz]
      obtain ⟨h₁,h₂⟩ := abs_lt.mp (hs x hx' z hz')
      constructor <;> linarith only [h₁,h₂]
    have hl := integral_mono_ae (integrable_const _) hi (hh.mono fun _ h => h.1)
    have hr := integral_mono_ae hi (integrable_const _) (hh.mono fun _ h => h.2)
    simp only [integral_const,probReal_univ,one_smul] at hl hr
    unfold meanOf
    constructor <;> linarith only [hl,hr]
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
  exact sub_self _

structure Pair (T : ℝ → ℝ) (p q b ν μ : ℝ) : Prop where
  valid : T ∈ classical.canonical
  order : p ≤ q
  range : q ≤ b
  source : 48.5 ≤ b
  early : ∀ x < p, T x ≤ 28.5
  before : ∀ x < q, T x ≤ 36.5
  after : ∀ᵐ x ∂classical.source, b < x → 44.864 ≤ T x
  fifth : Moment (Envelope.group (Ico p q)) T ν (-0.601) 0.601 0.000480
  fifth_mean : ν ∈ Icc (35.899665:ℝ) 35.899841
  fifth_mass : classical.source.real (Ico p q) ∈ Icc (8e-11:ℝ) 8.06e-11
  sixth : Moment (Envelope.group (Ico q b)) T μ (-0.128) 0.6007 0.000692
  sixth_mean : μ ∈ Icc (44.599316:ℝ) 44.617993
  sixth_mass : 3.378e-16 ≤ classical.source.real (Ico q b)

theorem pair_data (ht : T ∈ classical.canonical) (hg : Compared T θ c u)
    (s : Bool) (hu : U ∈ classical.canonical) (he : orient s T =ᵐ[classical.source] U)
    (hb : b ∈ Icc (48.5:ℝ) 49.4)
    (hp : ∀ x ∈ Ioo (Outer.Debit.position s c) b, orient s T x ∈ Icc (u s) (u s+0.50))
    (hafter : ∀ᵐ x ∂classical.source, b < x → 44.864 ≤ U x) :
    ∃ p q ν μ, Pair U p q b ν μ := by
  let p := previous s c
  let q := Outer.Debit.position s c
  have hh := packet_inputs ht hg s he hb hp
  have h₅ := (hg.packet_masses s hb.1).1
  have h₆ := (hg.packet_masses s hb.1).2
  have hpos : Positive p q := lt_of_lt_of_le (by norm_num) h₅.1
  have hj : Positive q b := lt_of_lt_of_le (by norm_num) h₆
  have hm : Moment (Envelope.group (Ico q b)) U (meanOf (segment q b) U)
      (-0.128) 0.6007 0.000692 := by
    letI : NullSingletonClass classical.source := ⟨fun z => gaussianReal_absolutelyContinuous 0
      classical.Vpos (measure_singleton z)⟩
    have hq : Envelope.group (Ico q b) = segment q b := by
      have h : Ioo q b =ᵐ[classical.source] Ico q b := Ioo_ae_eq_Ico
      rw [Envelope.group,Joint.Transfer23.segment,ProbabilityTheory.cond,ProbabilityTheory.cond,
        measure_congr h,Measure.restrict_congr_set h]
    rw [hq]
    haveI := hj.prob
    refine ⟨hu.1.sig,?_,?_,hh.2.2.2⟩
    · have hae : orient s T =ᵐ[segment q b] U :=
        (show ∀ᵐ x ∂classical.source, orient s T x = U x from he).filter_mono
          (show segment q b ≪ classical.source from cond_absolutelyContinuous).ae_le
      have hbox : ∀ᵐ x ∂segment q b, x ∈ Ioo q b := ae_cond_mem measurableSet_Ioo
      filter_upwards [hae,hbox] with x hx hx'
      rw [←hx]
      have h0 := (hg.ends s).2
      constructor
      · linarith only [hh.2.2.1.2,(hp x hx').1,h0.1]
      linarith only [hh.2.2.1.1,(hp x hx').2,h0.2]
    have hi : Integrable U (segment q b) := (hj.signal hu true).integrable (by norm_num)
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
    exact sub_self _
  refine ⟨p,q,_,_,hu,?_,?_,hb.1,?_,early_transfer ht hg s hu he,hafter,
    local_moment hu hpos hh.2.1 (fun x hx y hy => fifth_spread ht hg s x y hx hy) he,
    hh.1,Icc_subset_Icc (by norm_num) le_rfl h₅,hm,hh.2.2.1,h₆⟩
  · exact le_trans (hg.geography s).2.2.1.2 (le_trans (by norm_num) (hg.geography s).2.2.2.1)
  · exact le_trans (hg.geography s).2.2.2.2 (le_trans (by norm_num) hb.1)
  · intro x hx
    have hb : BddAbove (orient s T '' Iio p) := by
      refine ⟨orient s T p,?_⟩
      rintro _ ⟨y,hy,rfl⟩
      exact side_mono ht s (le_of_lt hy)
    apply le_of_not_gt
    intro h
    have hbad : Ioo x p ⊆ {y | ¬ orient s T y = U y} := by
      intro y hy h'
      have ha : orient s T y ≤ leftSignal (orient s T) p :=
        le_csSup hb (mem_image_of_mem _ (show y ∈ Iio p from hy.2))
      have hn := (mono_choice classical.Kpos (Remote.canonical_policy hu).opt) hy.1.le
      exact not_le_of_gt h (hn.trans (h'.symm.le.trans
        (ha.trans ((hg.fifth_trace ht s).trans (by norm_num)))))
    have hm : classical.source (Ioo x p) = 0 := measure_mono_null hbad (ae_iff.mp he)
    have hv := gaussianReal_absolutelyContinuous' 0 classical.Vpos hm
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hv
    exact not_le_of_gt (sub_pos.mpr hx) hv
theorem Pair.lower (d : Pair T p q b ν μ) (hy : 37.864 ≤ y)
    (hr : 35.899 ≤ r) (hs : r ≤ Hlo μ y)
    (hw : (r-35.899)*P₅ ν y ≤ (Hlo μ y-r)*P₆ μ y) : r ≤ classical.fit T y := by
  have ht := d.valid.1.sig
  have h₁ : r ≤ 44.621 := by
    have ha : 0 ≤ allowance 0.128 (max (-(y-μ)) 0) := by
      unfold allowance
      have h := le_max_right (-(y-μ)) 0
      positivity
    exact hs.trans ((sub_le_self _ (by positivity)).trans (d.sixth_mean.2.trans (by norm_num)))
  apply (signs ht _ _).1.mp
  rw [charge_split ht d.order d.range]
  have h₅ := d.fifth.fifth_charge d.fifth_mean d.fifth_mass hy hr
  have h₆ := (d.sixth.sixth_charge d.sixth_mass y r).1 hs
  have h₇ := charge_suffix (T:=T) (b:=b) (r:=r) (d.after.mono fun x hx hx' =>
    h₁.trans (le_trans (by norm_num) (hx hx'))) y
  linarith only [hw,h₅,h₆,h₇,charge_early ht d.early hy h₁]

theorem Pair.upper (d : Pair T p q b ν μ) (hy : y ≤ 51.864)
    (hr : 44.864 ≤ r) (hs : Hhi μ y ≤ r)
    (hw : 1.52e-22*8 ≤ (r-Hhi μ y)*P₆ μ y) : classical.fit T y ≤ r := by
  have ht := d.valid.1.sig
  apply (signs ht _ _).2.mp
  rw [charge_split ht d.order d.range]
  have h₀ := charge_nonneg (T:=T) (measurableSet_Iio (a:=p))
    (fun x hx => (d.early x hx).trans (le_trans (by norm_num) hr)) y
  have h₅ := charge_nonneg (T:=T) (measurableSet_Ico (a:=p) (b:=q))
    (fun x hx => (d.before x hx.2).trans (le_trans (by norm_num) hr)) y
  have h₆ := (d.sixth.sixth_charge d.sixth_mass y r).2 hs
  linarith only [hw,h₀,h₅,h₆,charge_tail ht d.source hy hr]

end Wits.Gaussian.V14.Inward.Jumps.Packet

end
end

-- V14NewActionsWideNat 7c4b130bc49437f734cc086254d6e4820c362b87744176b785930e7e424c5207
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.WideBill
open EndBand
set_option maxRecDepth 42000
set_option maxHeartbeats 18000000
set_option Elab.async false
variable {m M k i l r a b n p q t : ℕ} {x y z : ℝ}

def unit (j : ℕ) := (j:ℝ)/1000000

theorem unit_nn (j : ℕ) : 0 ≤ unit j := by unfold unit; positivity

theorem unit_mono : Monotone unit := fun _ _ h =>
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem unit_sub (a b : ℕ) : unit (a-b) = max (unit a-unit b) 0 := by
  rcases le_total b a with h|h
  · rw [max_eq_left (sub_nonneg.mpr (unit_mono h))]
    unfold unit
    rw [Nat.cast_sub h,sub_div]
  rw [Nat.sub_eq_zero_of_le h,max_eq_right (sub_nonpos.mpr (unit_mono h))]
  norm_num [unit]

theorem unit_add (a b : ℕ) : unit (a+b) = unit a + unit b := by
  unfold unit
  rw [Nat.cast_add,add_div]

theorem exp_upper (ha : 0 < en a b) (hb : 0 < b) :
    Real.exp ((a:ℝ)/b) ≤ (S:ℝ)/(en a b) := by
  have hh := minus_exp a b hb
  rw [value,Real.exp_neg,div_le_iff₀ sr,inv_mul_eq_div,
    le_div_iff₀ (Real.exp_pos _),mul_comm] at hh
  exact (le_div_iff₀ (by exact_mod_cast ha : 0 < (en a b:ℝ))).mpr hh

theorem root_upper (h : 0 < root b) :
    Real.exp (0.128 * unit b) ≤ (S:ℝ)/(root b) := by
  refine le_trans (Real.exp_le_exp.mpr (le_of_eq ?_)) (exp_upper (a:=128*b) (b:=1000*D) h (by decide))
  norm_num [unit,D]
  ring

theorem grow_upper (h : 0 < grow a) :
    Real.exp (0.601 * unit a) ≤ (S:ℝ)/(grow a) := by
  refine le_trans (Real.exp_le_exp.mpr (le_of_eq ?_)) (exp_upper (a:=601*a) (b:=1000*D) h (by decide))
  norm_num [unit,D]
  ring

theorem loss_upper (h : 0 < loss q) :
    Real.exp ((unit q)^2/2) ≤ (S:ℝ)/(loss q) := by
  refine le_trans (Real.exp_le_exp.mpr (le_of_eq ?_)) (exp_upper (a:=q*q) (b:=2*D^2) h (by decide))
  norm_num [unit,D]
  ring

theorem gain_lower (q : ℕ) : (gain q:ℝ)/S ≤ Real.exp ((unit q)^2/2) := by
  refine le_trans (plus_exp (q*q) (2*D^2) (by decide)) (Real.exp_le_exp.mpr (le_of_eq ?_))
  norm_num [unit,D]
  ring

theorem fee_up (a : ℕ) (ht : 0 < t) :
    0.000693*(unit a + 0.31)*((S:ℝ)/t) ≤ unit (up (693*(a+310000)*S) (D*t)) := by
  have hh := Geo.up_bound (693*(a+310000)*S) (show 0 < D*t from Nat.mul_pos (by decide) ht)
  change ((693*(a+310000)*S:ℕ):ℝ) ≤ (up (693*(a+310000)*S) (D*t):ℝ)*((D*t:ℕ):ℝ) at hh
  push_cast at hh
  rw [←mul_div_assoc,div_le_iff₀ (by exact_mod_cast ht : 0 < (t:ℝ))]
  unfold unit
  rw [show (D:ℝ)=1000000 by norm_num [D]] at hh
  linarith only [hh]

theorem fee_suffix (ht : 0 < t) :
    4e-6*((S:ℝ)/t) ≤ unit (up (4*S) t) := by
  have hh := Geo.up_bound (4*S) ht
  change ((4*S:ℕ):ℝ) ≤ (up (4*S) t:ℝ)*(t:ℝ) at hh
  push_cast at hh
  rw [←mul_div_assoc,div_le_iff₀ (by exact_mod_cast ht : 0 < (t:ℝ))]
  unfold unit
  linarith only [hh]

theorem far_box (hx : x ∈ Icc (unit m) (unit M)) (l : ℕ) :
    (unit l-x)^2 ≤ (unit (far m M l))^2 := by
  rw [←sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  have h₁ := unit_mono (le_max_left (M-l) (l-m))
  have h₂ := unit_mono (le_max_right (M-l) (l-m))
  rw [unit_sub] at h₁ h₂
  apply abs_le.mpr
  unfold far
  constructor <;> linarith only [hx.1,hx.2,le_max_left (unit M-unit l) 0,
    le_max_left (unit l-unit m) 0,h₁,h₂]

theorem frac_num (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    238700*((S:ℝ)/a)/((b:ℝ)/S)*(1+0.00133*((S:ℝ)/t)) =
      ((238700*S*S*(100000*t+133*S):ℕ):ℝ)/((100000*a*b*t:ℕ):ℝ) := by
  push_cast
  have hs := sr
  field_simp
  ring

theorem cap_floor (h : 0 < p) (q b : ℕ) :
    (unit b+8.965*((q:ℝ)/p))/(1+(q:ℝ)/p) ≤ unit (up (p*b+8965000*q) (q+p)) := by
  have hh := Geo.up_bound (p*b+8965000*q) (show 0 < q+p by omega)
  change ((p*b+8965000*q:ℕ):ℝ) ≤ (up (p*b+8965000*q) (q+p):ℝ)*((q+p:ℕ):ℝ) at hh
  push_cast at hh
  have hp : 0 < (p:ℝ) := by exact_mod_cast h
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul,mul_assoc _ ((q:ℝ)/p) _,div_mul_cancel₀ _ hp.ne',
    mul_assoc _ (1+(q:ℝ)/p) _,add_mul,one_mul,div_mul_cancel₀ _ hp.ne']
  unfold unit
  linarith only [hh]

theorem cap_price (h : 0 < p) (b k : ℕ) :
    0.398943*unit k*((S:ℝ)/p)*(unit b)^2 ≤
      (up (398943*k*S*b^2) p:ℝ)/10^24 := by
  have hh := Geo.up_bound (398943*k*S*b^2) h
  change ((398943*k*S*b^2:ℕ):ℝ) ≤ (up (398943*k*S*b^2) p:ℝ)*(p:ℝ) at hh
  push_cast at hh
  rw [←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast h : 0 < (p:ℝ))]
  unfold unit
  linarith only [hh]

end Wits.Gaussian.V14.WideBill

end
end

-- V14NewActionsWideReads 9d5670e949e2a501e2f0015113b1bd4790fff266697ca3e9488bc71aa423c2d8
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.WideBill
open EndBand Parameters TableBound InlineTransfer
open Inward.Reach.Joint.Window.EndpointGrid.NoiseMesh
set_option maxRecDepth 42000
set_option maxHeartbeats 14000000
set_option Elab.async false
variable {m M k j i l r n : ℕ} {x : ℝ}

private theorem factor : unitFactor ≤ 0.398943 := by
  have hb := normal_box.2
  norm_num [cLow,cHigh,prec] at hb
  linarith only [hb]

theorem near_zero (hx : x ∈ Ioc (unit l-44.864) (unit r-44.864)) :
    unit (max (U-r) (l-U)) ≤ |x| := by
  have hu : unit U = 44.864 := by norm_num [unit,U]
  rcases le_total (l-U) (U-r) with h|h
  · rw [max_eq_left h,unit_sub,hu]
    exact max_le (le_trans (by linarith only [hx.2]) (neg_le_abs x)) (abs_nonneg _)
  rw [max_eq_right h,unit_sub,hu]
  exact max_le (le_trans hx.1.le (le_abs_self x)) (abs_nonneg _)

theorem noise_peak (hp : 0 < peak l r) (hx : x ∈ Ioc (unit l-44.864) (unit r-44.864)) :
    bell x ≤ 0.398943*((S:ℝ)/peak l r) := by
  have he : (peak l r:ℝ)/S ≤ Real.exp (x^2/2) := by
    refine (gain_lower _).trans (Real.exp_le_exp.mpr ?_)
    have hh := pow_le_pow_left₀ (unit_nn _) (near_zero hx) 2
    rw [sq_abs] at hh
    exact div_le_div_of_nonneg_right hh (by norm_num)
  rw [bell_eq,Quad.shape,Real.exp_neg]
  apply mul_le_mul factor _ (by positivity) (by norm_num)
  rw [div_eq_mul_inv,←one_div]
  have hp' : 0 < (peak l r:ℝ) := by exact_mod_cast hp
  apply le_trans (one_div_le_one_div_of_le (div_pos hp' sr) he)
  rw [one_div,inv_div]

theorem noise_upper (hp : 0 < peak l (l+k)) :
    noise.real (Ioc (unit l-44.864) (unit (l+k)-44.864)) ≤
      0.398943 * unit k * ((S:ℝ)/peak l (l+k)) := by
  let a := unit l-44.864
  let b := unit (l+k)-44.864
  let v := 0.398943*((S:ℝ)/peak l (l+k))
  have hab : a ≤ b := sub_le_sub_right (unit_mono (Nat.le_add_right ..)) _
  have hi : Integrable bell := integrable_gaussianPDFReal _ _
  have hQ : TableBound.Q a - TableBound.Q b = ∫ x in Ioc a b, bell x := by
    rw [← rem₀,← rem₀]
    simp only [InlineTransfer.rem,pow_zero,div_one]
    rw [←Ioc_union_Ioi_eq_Ioi hab, setIntegral_union Ioc_disjoint_Ioi_same
        measurableSet_Ioi hi.integrableOn hi.integrableOn,add_sub_cancel_right]
  change noise.real (Ioc a b) ≤ _
  rw [mass hab,hQ]
  have hu : (∫ x in Ioc a b, bell x) ≤ ∫ _x in Ioc a b, v :=
    setIntegral_mono_on hi.integrableOn (integrable_const (μ:=volume.restrict (Ioc a b)) v)
      measurableSet_Ioc (fun _ hx => noise_peak hp hx)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hab] at hu
  refine hu.trans_eq ?_
  unfold a b v
  rw [unit_add]
  ring

theorem block_sum (m M k i n : ℕ) :
    block m M k i n = ∑ j ∈ Finset.range n, cell m M k (i+j) := by
  induction n generalizing i with
  | zero => simp [block]
  | succ n ih =>
    rw [block,ih,Finset.sum_range_succ',Nat.add_zero,add_comm]
    apply congrArg (fun t => t + cell m M k i)
    apply Finset.sum_congr rfl
    intro a _
    rw [show i+1+a = i+(a+1) by omega]

theorem budget_cells (hb : block m M k 0 n ≤ 117788137150000000000000) :
    (∀ j < n, 0 < safe m M (coord k j) (coord k j+k)) ∧
    (∑ j ∈ Finset.range n, noise.real (Ioc (unit (coord k j)-44.864)
      (unit (coord k j+k)-44.864))*unit (cap m M (coord k j) (coord k j+k))^2) ≤
      0.11778813715 := by
  rw [block_sum] at hb
  simp only [Nat.zero_add] at hb
  have hs (j : ℕ) (hj : j < n) : 0 < safe m M (coord k j) (coord k j+k) := by
    have hn := Finset.single_le_sum (f:=cell m M k) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr hj)
    by_contra! h
    have he : cell m M k j = D^4 := by simp only [cell,Nat.eq_zero_of_le_zero h,if_true]
    rw [he] at hn
    exact (by decide : ¬ D^4 ≤ 117788137150000000000000) (hn.trans hb)
  refine ⟨hs,?_⟩
  have h : ((∑ j ∈ Finset.range n, cell m M k j:ℕ):ℝ) ≤ 117788137150000000000000 :=
    by exact_mod_cast hb
  rw [Nat.cast_sum] at h
  refine le_trans (b:=∑ j ∈ Finset.range n, (cell m M k j:ℝ)/10^24) ?_ ?_
  · apply Finset.sum_le_sum
    intro j hj
    have hc := hs j (Finset.mem_range.mp hj)
    have hp : 0 < peak (coord k j) (coord k j+k) := by
      apply Nat.pos_of_ne_zero
      intro h₀
      simp [safe,h₀] at hc
    simp only [cell,if_neg hc.ne']
    exact (mul_le_mul_of_nonneg_right (noise_upper hp) (sq_nonneg _)).trans (cap_price hp _ _)
  rw [←Finset.sum_div]
  norm_num
  linarith only [h]

end Wits.Gaussian.V14.WideBill
end

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.WideBill
open EndBand Inward.Jumps.Packet
set_option maxRecDepth 42000
set_option maxHeartbeats 17000000
set_option Elab.async false
variable {m M k i l r a b n p q t : ℕ} {x y z μ ν : ℝ}

theorem safe_left (h : 0 < safe m M l r) :
    0 < root (M-l) ∧ 0 < loss (far m M l) ∧
    0 < gain (l-35899841) ∧ 0 < grow (l-35899000) := by
  have hn := h.ne'
  simp only [safe,den,Ne,Nat.mul_eq_zero,not_or] at hn
  exact ⟨Nat.pos_of_ne_zero hn.1.1.1.1,Nat.pos_of_ne_zero hn.1.2.1.1.2,
    Nat.pos_of_ne_zero hn.1.2.1.2,Nat.pos_of_ne_zero hn.1.2.2⟩

theorem safe_right (h : 0 < safe m M l r) :
    0 < grow (r-m) ∧ 0 < loss (far m M r) ∧ 0 < den m M l ∧ 0 < peak l r := by
  have hn := h.ne'
  simp only [safe,Ne,Nat.mul_eq_zero,not_or] at hn
  exact ⟨Nat.pos_of_ne_zero hn.1.1.1.2,Nat.pos_of_ne_zero hn.1.1.2,
    Nat.pos_of_ne_zero hn.1.2,Nat.pos_of_ne_zero hn.2⟩

theorem kernel6 (hm : μ ∈ Icc (unit m) (unit M)) (ha : 0 < loss (far m M l)) :
    1 ≤ ((S:ℝ)/loss (far m M l))*W (unit l) μ := by
  rw [←div_le_iff₀ (Wpos _ _),one_div,W,←Real.exp_neg,←neg_div,neg_neg,sub_sq_comm]
  exact le_trans (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (far_box hm _) (by norm_num))) (loss_upper ha)

theorem kernel5 (hn : ν ∈ Icc (35.899665:ℝ) 35.899841) (hl : 37.864 ≤ unit l)
    (hb : 0 < gain (l-35899841)) :
    W (unit l) ν ≤ 1/((gain (l-35899841):ℝ)/S) := by
  have hs := sr
  have hp : 0 < (gain (l-35899841):ℝ)/S := by positivity
  rw [W,neg_div,Real.exp_neg,←one_div]
  apply one_div_le_one_div_of_le hp
  refine (gain_lower _).trans (Real.exp_le_exp.mpr ?_)
  rw [sub_sq_comm ν]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply pow_le_pow_left₀ (unit_nn _)
  rw [unit_sub]
  have he : unit 35899841 = 35.899841 := by norm_num [unit]
  rw [he]
  exact max_le (sub_le_sub_left hn.2 _) (by linarith only [hl,hn.2])

theorem rate5 (hn : ν ∈ Icc (35.899665:ℝ) 35.899841) (hl : 37.864 ≤ unit l)
    (hc : 0 < grow (l-35899000)) :
    1 + rate 0.601 (unit l-ν)*0.000480 ≤
      1 + 0.00133*((S:ℝ)/grow (l-35899000)) := by
  have he : Real.exp (0.601*(unit l-ν)) ≤ (S:ℝ)/grow (l-35899000) := by
    refine le_trans (Real.exp_le_exp.mpr ?_) (grow_upper hc)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [unit_sub,show unit 35899000 = 35.899 by norm_num [unit]]
    exact le_max_of_le_left (by linarith only [hn.1])
  apply add_le_add le_rfl
  unfold rate
  rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num)]
  linarith only [he,Real.exp_pos (0.601*(unit l-ν)),hl,hn.2]

private theorem ratio_combine {A B C H : ℝ} (hh : 1 ≤ A*H)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hp : 0 < H) :
    8.06e-11*(1/B)*(1+0.00133*C) ≤ 238700*A/B*(1+0.00133*C)*(3.378e-16*H*0.999654) := by
  refine le_trans (le_mul_of_one_le_right (by positivity) hh) ?_
  have h : 0 ≤ A/B*(1+0.00133*C)*H := by positivity
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem density_ratio (hm : μ ∈ Icc (unit m) (unit M))
    (hn : ν ∈ Icc (35.899665:ℝ) 35.899841) (hl : 37.864 ≤ unit l)
    (hs : 0 < safe m M l r) :
    P₅ ν (unit l) ≤ ((num l:ℝ)/den m M l)*P₆ μ (unit l) := by
  obtain ⟨_,ha,hb,hc⟩ := safe_left hs
  have hs₁ := sr
  have h₁ := kernel5 hn hl hb
  have h₂ := rate5 hn hl hc
  have h₃ : 0 ≤ 1+rate 0.601 (unit l-ν)*0.000480 :=
    add_nonneg zero_le_one (mul_nonneg (rate_nonneg _ _) (by norm_num))
  have h₄ := mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 8.06e-11))
    h₂ h₃ (by positivity)
  refine h₄.trans ?_
  rw [num,den,←frac_num ha hb hc,P₆]
  exact ratio_combine (kernel6 hm ha)
    (div_nonneg sr.le (Nat.cast_nonneg _))
    (div_nonneg (Nat.cast_nonneg _) sr.le)
    (div_nonneg sr.le (Nat.cast_nonneg _)) (Wpos _ _)

theorem fee_move {b t : ℕ} {c a : ℝ}
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hh : a ≤ unit b)
    (ht : 0 < t) (he : Real.exp (c * unit b) ≤ (S:ℝ)/t) :
    allowance c a*0.000692/0.999654 ≤ unit (up (693*(b+310000)*S) (D*t)) := by
  have hp : Real.exp (c*a) ≤ (S:ℝ)/t :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh hc)).trans he
  have hf := mul_le_mul (add_le_add_right hh (0.31:ℝ)) hp (Real.exp_pos _).le
    (by have := unit_nn b; positivity)
  refine le_trans ?_ (fee_up b ht)
  rw [allowance,div_le_iff₀ (by norm_num)]
  linarith only [hf,mul_nonneg (show 0 ≤ a+0.31 by linarith only [ha]) (Real.exp_pos (c*a)).le]

theorem margin_bound (hm : μ ∈ Icc (unit m) (unit M)) (hs : 0 < safe m M l r) :
    44.864-Hlo μ (unit l) ≤ unit (margin m M l) := by
  have hb : max (-(unit l-μ)) 0 ≤ unit (M-l) := by
    rw [unit_sub,neg_sub]
    exact max_le_max (sub_le_sub_right hm.2 _) le_rfl
  have hf := fee_move (by norm_num : (0:ℝ) ≤ 0.128) (le_max_right _ _) hb
    (safe_left hs).1 (root_upper (safe_left hs).1)
  rw [margin,unit_add,unit_sub,show unit U = 44.864 by norm_num [unit,U],Hlo]
  linarith only [hf,hm.1,le_max_left (44.864-unit m) 0]

theorem top_bound (hm : μ ∈ Icc (unit m) (unit M)) (hs : 0 < safe m M l r) :
    Hhi μ (unit r)+4e-6*((S:ℝ)/loss (far m M r)) ≤ unit (top m M r) := by
  obtain ⟨hg,hp,_⟩ := safe_right hs
  have ha : max (unit r-μ) 0 ≤ unit (r-m) := by
    rw [unit_sub]
    exact max_le_max (sub_le_sub_left hm.1 _) le_rfl
  have hf := fee_move (by norm_num : (0:ℝ) ≤ 0.601) (le_max_right _ _) ha hg (grow_upper hg)
  rw [top,unit_add,unit_add,Hhi]
  exact add_le_add (add_le_add hm.2 hf) (fee_suffix hp)

end Wits.Gaussian.V14.WideBill
end

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.WideBill
open EndBand Inward.Jumps.Packet Inward Reference Parameters
set_option maxRecDepth 40000
set_option maxHeartbeats 14000000
set_option Elab.async false
variable {T : ℝ → ℝ} {m M k i l r : ℕ} {p q b x y z μ ν : ℝ}

theorem hlo_min (hm : μ ∈ Icc (44.599316:ℝ) 44.617993) (hy : 37.864 ≤ y) :
    35.899 ≤ Hlo μ y := by
  let a := max (-(y-μ)) 0
  have h0 : 0 ≤ a := le_max_right _ _
  have h1 : a ≤ 7 := max_le (by linarith only [hm.2,hy]) (by norm_num)
  have he : Real.exp (0.128*a) ≤ 2.8 := by
    exact (Real.exp_le_exp.mpr (show 0.128*a ≤ 1 by linarith only [h1])).trans
      (by linarith only [Real.exp_one_lt_d9])
  have ht := mul_le_mul (add_le_add_right h1 (0.31:ℝ)) he
    (Real.exp_pos _).le (by norm_num)
  change 35.899 ≤ μ - (a+0.31)*Real.exp (0.128*a)*0.000692/0.999654
  rw [le_sub_iff_add_le,←le_sub_iff_add_le',div_le_iff₀ (by norm_num)]
  linarith only [ht,hm.1]

theorem read_lower (d : Pair T p q b ν μ) (hm : μ ∈ Icc (unit m) (unit M))
    (hl : 37.864 ≤ unit l) (hs : 0 < safe m M l r) :
    44.864-unit (cap m M l r) ≤ classical.fit T (unit l) := by
  have hq : 0 ≤ P₆ μ (unit l) := by unfold P₆; have := Wpos (unit l) μ; positivity
  rcases le_total (44.864-unit (cap m M l r)) 35.899 with he|he
  · exact he.trans (d.lower hl le_rfl (hlo_min d.sixth_mean hl)
      (by rw [sub_self,zero_mul];exact mul_nonneg (sub_nonneg.mpr (hlo_min d.sixth_mean hl)) hq))
  let c := (num l:ℝ)/den m M l
  have hc : 0 ≤ c := by exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ha : (unit (margin m M l)+8.965*c)/(1+c) ≤ unit (cap m M l r) :=
    (cap_floor (safe_right hs).2.2.1 (num l) (margin m M l)).trans (unit_mono (le_max_left _ _))
  have hu := (div_le_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one hc)).mp ha
  have hw : (44.864-unit (cap m M l r)-35.899)*c ≤
      Hlo μ (unit l)-(44.864-unit (cap m M l r)) := by
    linarith only [hu,margin_bound hm hs]
  have hv := le_trans (mul_nonneg (sub_nonneg.mpr he) hc) hw
  apply d.lower hl he (sub_nonneg.mp hv)
  apply le_trans (mul_le_mul_of_nonneg_left (density_ratio hm d.fifth_mean hl hs) (sub_nonneg.mpr he))
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right hw hq

theorem read_upper (d : Pair T p q b ν μ) (hm : μ ∈ Icc (unit m) (unit M))
    (hr : unit r ∈ Icc (37.864:ℝ) 51.864) (hs : 0 < safe m M l r) :
    classical.fit T (unit r) ≤ 44.864+unit (cap m M l r) := by
  have hcap := unit_mono (le_max_right (lo m M l) (min (70*D) (top m M r-U)))
  change unit _ ≤ unit (cap m M l r) at hcap
  rcases le_total (70*D) (top m M r-U) with he|he
  · rw [min_eq_left he,show unit (70*D) = 70 by norm_num [unit,D]] at hcap
    have hh := ClassicalBounds.residual d.valid 44.864 (unit r-44.864)
    rw [show 44.864+(unit r-44.864)=unit r by ring,abs_of_pos (by norm_num : (0:ℝ) < 44.864)] at hh
    have hz : |unit r-44.864| ≤ 7 := abs_le.mpr
      ⟨by linarith only [hr.1],by linarith only [hr.2]⟩
    linarith only [(abs_le.mp hh).1,hcap,hz]
  rw [min_eq_right he,unit_sub,show unit U = 44.864 by norm_num [unit,U]] at hcap
  let f := (S:ℝ)/loss (far m M r)
  have hf : 0 ≤ f := by exact div_nonneg sr.le (Nat.cast_nonneg _)
  have hw : 4e-6*f ≤ (44.864+unit (cap m M l r))-Hhi μ (unit r) := by
    have hu := (le_max_left (unit (top m M r)-44.864) 0).trans hcap
    unfold f
    linarith only [hu,top_bound hm hs]
  refine d.upper hr.2 (le_add_of_nonneg_right (unit_nn _))
    (sub_nonneg.mp ((mul_nonneg (by norm_num) hf).trans hw)) ?_
  have hq : 0 ≤ P₆ μ (unit r) := by unfold P₆; have := Wpos (unit r) μ; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right hw hq)
  unfold f P₆
  linarith only [kernel6 hm (safe_right hs).2.1]

end Wits.Gaussian.V14.WideBill
end

end

-- V14NewActionsRetain a5c707a02ad61777ec676f56461ce28a620c0cd6ca5844be85d9b9033ae7ce82
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Packet
open Remote Reference Parameters InlineTransfer Adjacent ClassicalBounds Central
open Reach.Joint.Window Reach.Joint.Window.EndpointGrid Reach.Joint.Window.EndpointGrid.NoiseMesh
set_option maxHeartbeats 15000000
set_option maxRecDepth 51000
set_option Elab.async false

/- Adapt V14SixteenSource, Packet, Mass to the closed interval. -/

section
variable {T : ℝ → ℝ} {c z : ℝ}

def LeftOf (T : ℝ → ℝ) : Prop := ∀ x < 49.4, T x < T 49.4

theorem preimage_cut (ht : T ∈ classical.canonical) (hl : LeftOf T) :
    T ⁻¹' Iio (T 49.4) = Iio 49.4 := by
  ext x
  rw [mem_preimage,mem_Iio,mem_Iio]
  exact ⟨fun h => lt_of_not_ge fun hx =>
    (not_le_of_gt h) (mono_choice classical.Kpos (Remote.canonical_policy ht).opt hx),hl x⟩

theorem tail_identity (ht : T ∈ classical.canonical) (hl : LeftOf T) :
    (classical.source.map T).real (Ici (T 49.4)) = classical.source.real (Ici 49.4) := by
  unfold Measure.real
  rw [Measure.map_apply ht.1.sig measurableSet_Ici,←compl_Iio,Set.preimage_compl,
    preimage_cut ht hl,compl_Iio]

theorem split_integral (ht : T ∈ classical.canonical) (hl : LeftOf T)
    (hc : c ≤ 49.4) {f : ℝ → ℝ} (hm : Measurable f)
    (hf : Integrable f (classical.source.map T)) :
    (∫ x in Iio (T 49.4), f x ∂classical.source.map T) =
      (∫ x in Iio c, f (T x) ∂classical.source) +
      ∫ x in Ico c 49.4, f (T x) ∂classical.source := by
  rw [setIntegral_map measurableSet_Iio hm.aestronglyMeasurable ht.1.sig.aemeasurable,preimage_cut ht hl]
  have hi : Integrable (fun x => f (T x)) classical.source :=
    hf.comp_measurable ht.1.sig
  have hd : Disjoint (Iio c) (Ico c 49.4) := disjoint_left.mpr fun _ hx hy => not_le.mpr hx hy.1
  have hu : Iio (49.4:ℝ) = Iio c ∪ Ico c 49.4 := by
    ext x
    simp only [mem_Iio,mem_Ico,mem_union]
    constructor
    · intro hx
      exact (lt_or_ge x c).imp_right fun g => ⟨g,hx⟩
    rintro (h|h)
    · exact h.trans_le hc
    exact h.2
  rw [hu,setIntegral_union hd measurableSet_Ico hi.integrableOn hi.integrableOn]

theorem discard_early (ht : T ∈ classical.canonical) (hl : LeftOf T)
    (hc : c ≤ 49.4) (he : ∀ x < c, T x ≤ T 49.4-10) (z : ℝ) :
    let law := classical.source.map T
    let v := T 49.4
    let m := ∫ x in Ico c 49.4, W (v+z) (T x) ∂classical.source
    let g := ∫ x in Ico c 49.4, (v-T x)*W (v+z) (T x) ∂classical.source
    m ≤ prefixMass law v (-z) ∧
    g + 10*(prefixMass law v (-z)-m) ≤ prefixGap law v (-z) := by
  letI : IsProbabilityMeasure (classical.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  let v := T 49.4
  let y := v+z
  have hw := Zint (classical.source.map T) y
  have hg := gap_integrable (classical.source.map T) v y
  have hp : 0 ≤ ∫ x in Iio c, W y (T x) ∂classical.source :=
    integral_nonneg (fun x => (Wpos ..).le)
  have ha : 10 * (∫ x in Iio c, W y (T x) ∂classical.source) ≤
      ∫ x in Iio c, (v-T x)*W y (T x) ∂classical.source := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on ((hw.comp_measurable ht.1.sig).const_mul _).integrableOn
      (hg.comp_measurable ht.1.sig).integrableOn measurableSet_Iio
    intro x hx
    exact mul_le_mul_of_nonneg_right (by change (10:ℝ) ≤ T 49.4-T x; linarith only [he x hx])
      (Wpos ..).le
  dsimp only
  unfold prefixMass prefixGap
  rw [sub_neg_eq_add,split_integral ht hl hc (Wcont y).measurable hw,
    split_integral ht hl hc (show Measurable (fun t => (v-t)*W y t) from
      (measurable_const.sub measurable_id).mul (Wcont y).measurable) hg]
  exact ⟨le_add_of_nonneg_left hp,by rw [add_sub_cancel_right,add_comm];exact add_le_add ha le_rfl⟩

end

section
variable {T : ℝ → ℝ} {c z μ : ℝ}

def relative (c : ℝ) := classical.source.real (Ico c 49.4) / classical.source.real (Ici 49.4)

theorem split_scale (ht : T ∈ classical.canonical) (hl : LeftOf T) (c μ z : ℝ) :
    suffixUnit (classical.source.map T) (T 49.4) (-z) *
      factors (T 49.4) μ z (relative c) =
      classical.source.real (Ico c 49.4) * W (T 49.4+z) μ := by
  have h₀ : 0 < classical.source.real (Ici 49.4) := by
    rw [←tail_identity ht hl]
    exact right_mass ht _
  have he : W (T 49.4+z) μ =
      W (T 49.4+z) (T 49.4) * Real.exp (-(T 49.4-μ)*(z+(T 49.4-μ)/2)) := by
    unfold W
    rw [←Real.exp_add]
    congr 1
    ring
  unfold suffixUnit factors relative
  rw [tail_identity ht hl,sub_neg_eq_add,he]
  field_simp

theorem packet_keep (ht : T ∈ classical.canonical) (hl : LeftOf T)
    (hc : c ≤ 49.4) (he : ∀ x < c, T x ≤ T 49.4-10)
    (hs : classical.source (Ico c 49.4) ≠ 0)
    (h : Moment (Envelope.group (Ico c 49.4)) T μ (-0.128) 0.6007 0.000692) (z : ℝ) :
    Retained T (Envelope.group (Ico c 49.4)) μ (relative c) z := by
  have hg := discard_early ht hl hc he z
  dsimp only at hg
  rw [set_likelihood hs T μ (T 49.4+z),h.set_query hs (T 49.4+z) (T 49.4),
    show T 49.4 + z - μ = T 49.4 - μ + z by ring] at hg
  unfold Retained
  dsimp only
  rw [split_scale ht hl]
  exact hg

theorem packet_window (ht : T ∈ classical.canonical) (hl : LeftOf T)
    (hc : c ≤ 49.4) (he : ∀ x < c, T x ≤ T 49.4-10)
    (hs : classical.source (Ico c 49.4) ≠ 0)
    (h : Moment (Envelope.group (Ico c 49.4)) T μ (-0.128) 0.6007 0.000692)
    (hv : T 49.4 ∈ Icc (52.63:ℝ) 54.25) (hm : μ ∈ Icc (44.599:ℝ) 44.618)
    (hr : 13290000 ≤ relative c) : PacketPrices T := by
  letI : IsProbabilityMeasure (Envelope.group (Ico c 49.4)) := cond_isProbabilityMeasure hs
  refine ⟨μ,hm,?_⟩
  intro j hj
  have hz : NoiseMesh.edge (j+1) ∈ Icc (-5.8:ℝ) (-1.5) :=
    ⟨le_trans (by norm_num [NoiseMesh.edge] : -5.8 ≤ NoiseMesh.edge 0)
       (edge_mono (Nat.zero_le _)),
      (edge_mono (show j+1 ≤ 860 from hj)).trans (by norm_num [NoiseMesh.edge])⟩
  exact retained_packet ht hv hm hr h hz (packet_keep ht hl hc he hs h _)

end

section
variable {T : ℝ → ℝ} {θ μ c : ℝ}

theorem right_mass_cap : classical.source.real (Ici 49.4) ≤ 2.5417e-23 := by
  have hh : dens classical 49.4 ≤ 5.0728e-23 :=
    strip_upper (n:=48807200) (m:=157288000000000000000000000000)
      (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  rw [state_noise]
  apply le_trans (mills67 (by norm_num : (0:ℝ) < 49.4/5)).2
  unfold series6 series4
  rw [state_bell]
  norm_num at hh ⊢
  linarith only [hh]

theorem ratio_of_mass (h : 3.378e-16 ≤ classical.source.real (Ico c 49.4)) :
    13290000 ≤ relative c ∧ classical.source (Ico c 49.4) ≠ 0 := by
  constructor
  · apply (le_div_iff₀ (lt_of_lt_of_le (by norm_num) suffix_floor)).mpr
    linarith only [h,right_mass_cap]
  intro hc
  rw [Measure.real,hc,ENNReal.toReal_zero] at h
  norm_num at h


end

end Wits.Gaussian.V14.Inward.Jumps.Packet

end
end

-- V14NewActionsEndpoint c76a41c3c9d657af15f00a10c9b8eae13dfedf759a136e6f8d58a8b22a2a8864
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Packet
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid
open Joint.Transfer23 Joint.Transfer23.Nominal InlineTransfer Rebase
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
set_option Elab.async false
variable {T U : ℝ → ℝ} {θ q w r v : ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}

theorem group_segment (q : ℝ) : Envelope.group (Ico q 49.4) = segment q 49.4 := by
  letI : NullSingletonClass classical.source := ⟨fun z => gaussianReal_absolutelyContinuous 0
    classical.Vpos (measure_singleton z)⟩
  have he : Ioo q 49.4 =ᵐ[classical.source] Ico q 49.4 := Ioo_ae_eq_Ico
  rw [Envelope.group,Joint.Transfer23.segment,ProbabilityTheory.cond,ProbabilityTheory.cond,
    measure_congr he,Measure.restrict_congr_set he]

theorem Data.moments (d : Data U q) (hu : U ∈ classical.canonical) :
    Moment (Envelope.group (Ico q 49.4)) U (meanOf (segment q 49.4) U) (-0.128) 0.6007 0.000692 := by
  rw [group_segment]
  haveI := d.positive.prob
  refine ⟨hu.1.sig,?_,?_,d.variance⟩
  · filter_upwards [ae_cond_mem (μ:=classical.source) (show MeasurableSet (Ioo q 49.4)
      from measurableSet_Ioo)] with x hx
    constructor
    · linarith only [d.mean.2,(d.box x hx).1]
    linarith only [d.mean.1,(d.box x hx).2]
  rw [integral_sub ((d.signal hu).integrable (by norm_num)) (integrable_const _),
    integral_const,probReal_univ,one_smul]
  exact sub_self _

theorem Data.prices (d : Data U q) (hu : U ∈ classical.canonical)
    (hs : Start U q w) (e : ClosedExit U (classical.fit U) q w 49.4 (U 49.4))
    (hv : U 49.4 ∈ Ioo (52.63:ℝ) 54.25) : PacketPrices U := by
  have hl : LeftOf U := fun x hx =>
    (packet_closed hs (best_of_canonical hu) e hx).1.trans_lt
      (lt_trans (by norm_num) hv.1)
  obtain ⟨hr,hn⟩ := ratio_of_mass d.mass
  exact packet_window hu hl (by linarith only [d.cut.2])
    (fun x hx => by linarith only [d.early x hx,hv.1]) hn (d.moments hu)
    (Ioo_subset_Icc_self hv) (Icc_subset_Icc (by norm_num) (by norm_num) d.mean) hr

/-- The price of the alternative 44.864 alone now rules out the
    entire closed-endpoint departure range. The packet, prefix,
    tilted correction and band tables are all proved internally. -/
theorem Data.deny (d : Data U q) (hu : U ∈ classical.canonical)
    (hs : Start U q w) (e : ClosedExit U (classical.fit U) q w 49.4 (U 49.4))
    (hi : Incumbent (classical.fit U)) : False := by
  have hv := filter_edge hu hs e hi
  obtain ⟨hr,hh⟩ := edge_price EndBand.band_tables hu (d.prices hu hs e hv) hi hv
  have he := middle_precise hu.1.sig hs (best_of_canonical hu) hr.1.le hi e
    (d.prefix hu (Ioo_subset_Icc_self hr))
  exact not_le_of_gt hh (le_trans (by norm_num) he)

theorem endpoint (ht : T ∈ classical.canonical) (a : LocalData T θ c u)
    (s : Bool) (hi : Incumbent (classical.fit (orient s T))) :
    mirror s 49.4 ∉ Gain.jumps T := by
  intro hh
  obtain ⟨U,hu,he,hj⟩ := choose_endpoint ht s hh
  obtain ⟨hs,_,e⟩ := candidate ht a s hu he hj
  have hf : classical.fit (orient s T) = classical.fit U := congrArg post (Measure.map_congr he)
  rw [hf] at hi
  exact (transfer ht a s hu he hs e).deny hu hs e hi

theorem closed (ht : T ∈ classical.canonical) (a : LocalData T θ c u)
    (hθ : |θ-Arc.pinned| < 9.685e-10)
    (hr : radius T θ (moves θ c) ≤ 2.344e-12)
    (hi : ∀ s, Incumbent (classical.fit (orient s T))) :
    ClosedSix T (Arc.offset θ (moves θ c)) :=
  closed_of_clear (open_six ht a hθ hr) fun s => endpoint ht a s (hi s)

end Wits.Gaussian.V14.Inward.Jumps.Packet

end
end

-- V14NewActionsWideResult bd6e1a1ae03dce3b8440cdab3e53a0fff12dbbb207fd0e1c186f8f0d297035af
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.WideBill
open Parameters Reference Inward Inward.Jumps Inward.Jumps.Packet Inward.Reach
set_option maxRecDepth 42000
set_option maxHeartbeats 15000000
set_option Elab.async false
variable {T : ℝ → ℝ} {m M n k : ℕ} {p q b μ ν : ℝ}

theorem mesh (d : Pair T p q b ν μ) (hm : μ ∈ Icc (unit m) (unit M))
    (hn : k*n = 14000000) (hb : block m M k 0 n ≤ 117788137150000000000000) :
    Trial.Price T := by
  let a := fun j => unit (coord k j)-44.864
  let e := fun j => unit (cap m M (coord k j) (coord k j+k))
  have ha : Monotone a := fun _ _ h =>
    sub_le_sub_right (unit_mono (Nat.add_le_add_left (Nat.mul_le_mul_left k h) 37864000)) _
  have h₀ : a 0 = -7 := by norm_num [a,unit,coord]
  have h₁ : a n = 7 := by
    change unit (37864000+k*n)-44.864 = 7
    rw [hn]
    norm_num [unit]
  have hs (j : ℕ) : coord k (j+1) = coord k j+k := by rw [coord,coord,Nat.mul_succ,Nat.add_assoc]
  obtain ⟨hc,hd⟩ := budget_cells hb
  refine ⟨n,a,e,ha,h₀,h₁,?_,?_⟩
  · intro j hj
    have hl : 37.864 ≤ unit (coord k j) := by
      have hh := h₀.symm.trans_le (ha (Nat.zero_le j))
      unfold a at hh
      linarith only [hh]
    have hu : unit (coord k j+k) ∈ Icc (37.864:ℝ) 51.864 := by
      have hh := (ha (show j+1 ≤ n from hj)).trans_eq h₁
      unfold a at hh
      rw [hs] at hh
      exact ⟨hl.trans (unit_mono (Nat.le_add_right ..)),by linarith only [hh]⟩
    unfold a e
    rw [hs,show 44.864+(unit (coord k j)-44.864)=unit (coord k j) by ring,
      show 44.864+(unit (coord k j+k)-44.864)=unit (coord k j+k) by ring]
    exact ⟨read_lower d hm hl (hc j hj),read_upper d hm hu (hc j hj)⟩
  simp only [a,e,hs]
  exact hd

/-- The same bound applies to the entire family of actual exits,
    including a right-hand exit at exactly 49.4. -/
theorem incumbent (d : Pair T p q b ν μ) : Incumbent (classical.fit T) := by
  apply Trial.incumbent d.valid
  rcases le_total μ 44.602 with h|h
  · apply mesh (m:=44599316) (M:=44602000) (n:=17500) (k:=800) d _ (by decide)
      (total_0.trans_le (by decide))
    exact ⟨le_trans (by norm_num [unit]) d.sixth_mean.1,h.trans (by norm_num [unit])⟩
  apply mesh (m:=44602000) (M:=44618000) (n:=5000) (k:=2800) d _ (by decide)
    (total_1.trans_le (by decide))
  exact ⟨le_trans (by norm_num [unit]) h,d.sixth_mean.2.trans (by norm_num [unit])⟩

end Wits.Gaussian.V14.WideBill

namespace Wits.Gaussian.V14.Inward.Jumps.Packet
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid
open Joint.Transfer23 Joint.Transfer23.Nominal InlineTransfer Rebase
set_option maxHeartbeats 11000000
set_option maxRecDepth 30000
set_option Elab.async false
variable {T U : ℝ → ℝ} {θ b v : ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}

theorem for_exit (ht : T ∈ classical.canonical) (hg : Compared T θ c u)
    (s : Bool) (e : ClosedExit (orient s T) (classical.fit (orient s T))
      (Outer.Debit.position s c) (u s) b v) : Incumbent (classical.fit (orient s T)) := by
  obtain ⟨U,hu,he⟩ : ∃ U ∈ classical.canonical, orient s T =ᵐ[classical.source] U := by
    cases s
    · exact reflect_rep ht
    exact ⟨T,ht,.rfl⟩
  have ha : ∀ᵐ x ∂classical.source, b < x → 44.864 ≤ U x := by
    filter_upwards [he] with x hx
    rw [←hx]
    exact fun h => le_trans (by linarith only [(hg.ends s).2.1,e.high]) (e.after x h)
  obtain ⟨p,q,ν,μ,d⟩ := pair_data ht hg s hu he e.where_at e.before ha
  rw [show classical.fit (orient s T) = classical.fit U from congrArg post (Measure.map_congr he)]
  exact WideBill.incumbent d

theorem old (ht : T ∈ classical.canonical) (a : Earlier T θ c u) (m : Middle T c)
    (s : Bool) (b v : ℝ) (e : Exit (orient s T) (classical.fit (orient s T))
      (Outer.Debit.position s c) (u s) b v) : Incumbent (classical.fit (orient s T)) :=
  for_exit ht (pre_exit ht a m) s (b:=b) (v:=v)
    ⟨⟨e.where_at.1,e.where_at.2.le⟩,e.high,e.best,e.before,e.after⟩

theorem no_endpoint (ht : T ∈ classical.canonical) (a : LocalData T θ c u)
    (s : Bool) : mirror s 49.4 ∉ Gain.jumps T := by
  intro hh
  obtain ⟨U,hu,he,hj⟩ := choose_endpoint ht s hh
  obtain ⟨hs,_,e⟩ := candidate ht a s hu he hj
  have hg := pre_exit ht a.start a.regular
  have ha : ∀ᵐ x ∂classical.source, (49.4:ℝ) < x → 44.864 ≤ U x := by
    filter_upwards with x
    exact fun h => le_trans (by linarith only [hs.anchor.1,e.high]) (e.after x h)
  obtain ⟨p,q,ν,μ,d⟩ := pair_data ht hg s hu he e.where_at (outer_band ht a s).band ha
  exact (transfer ht a s hu he hs e).deny hu hs e (WideBill.incumbent d)

theorem exact_six (ht : T ∈ classical.canonical) (a : LocalData T θ c u)
    (hθ : |θ-Arc.pinned| < 9.685e-10)
    (hr : radius T θ (moves θ c) ≤ 2.344e-12) :
    ClosedSix T (Arc.offset θ (moves θ c)) :=
  closed_of_clear (open_six ht a hθ hr) (no_endpoint ht a)

end Wits.Gaussian.V14.Inward.Jumps.Packet

end
end

-- V14NewActionsIntegrated 55f464ab19354b8f3ecf590d18b9994ad7f526b43e5939bd545299e99c6c3fb2
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid
open Joint.Transfer23 InlineTransfer Rebase
open V13.FixedPath SplitTotals
set_option maxHeartbeats 9000000
set_option maxRecDepth 21000
set_option Elab.async false
variable {d : Fin 12 → ℝ} {T U S h : ℝ → ℝ} {θ r v : ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}


/-- Complete transfer of the two actual packet tests, the 44.864
    comparison and the shifted stationary price. No grid, incumbent,
    posterior, terminal correction or exit exclusion is an input. -/
theorem prohibit (ht : T ∈ classical.canonical) (a : Earlier T θ c u)
    (m : Middle T c) (s : Bool) (r v : ℝ)
    (e : Exit (orient s T) (classical.fit (orient s T))
      (Outer.Debit.position s c) (u s) r v) : False := by
  have d := Packet.ray ht a m s e
  have hi := Packet.old ht a m s r v e
  have hv := (long_only d.meas d.start d.selected e hi).1
  obtain ⟨U,hu,he⟩ : ∃ U ∈ classical.canonical, orient s T =ᵐ[classical.source] U := by
    cases s
    · exact reflect_rep ht
    exact ⟨T,ht,.rfl⟩
  exact Packet.Mobile.deny d hu he hi hv.le

theorem exits_checked (ht : T ∈ classical.canonical) (a : Earlier T θ c u)
    (m : Middle T c) : LocalData T θ c u :=
  ⟨a,m,Packet.old ht a m,fun s r v e => (prohibit ht a m s r v e).elim⟩

theorem prior_to_cover (h : PriorCover) : Joint.Cover := by
  intro S hs
  obtain ⟨T,ht,he,θ,c,u,a,m,n,f,g⟩ := h S hs
  exact ⟨T,ht,he,θ,c,u,exits_checked ht a m,n,f,g⟩

end Wits.Gaussian.V14.Inward.Jumps

end
end

