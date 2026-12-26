/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17Half

@[expose] public section

/-! E.17, risk tables by an analytic mesh, step 7: the integral of the analytic part of the square
against the mesh sum with the step `0.4/y`. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.R17
set_option exponentiation.threshold 2000   -- 4.36: norm_num leaves powers above 256 as they are
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep Inward.Reach.Joint.CutData.Sweep.Light.Risk
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {a c x y k l β c₀ c₁ k₀ κ : ℝ} {m : ℕ} {F F₁ F₂ : ℂ → ℂ} {f f₁ f₂ g g₁ g₂ : ℝ → ℝ}

/-! ### Sums of exponentials -/
def es (L : List (ℝ×ℝ)) (x : ℝ) : ℝ := (L.map fun p => p.1*Real.exp (p.2*x)).sum
def ei (L : List (ℝ×ℝ)) : ℝ := (L.map fun p => p.1*Real.exp (p.2^2/2)).sum
theorem es_cons (p : ℝ×ℝ) (L : List (ℝ×ℝ)) (x : ℝ) : es (p::L) x = p.1*Real.exp (p.2*x)+es L x := by simp [es]
theorem ei_cons (p : ℝ×ℝ) (L : List (ℝ×ℝ)) : ei (p::L) = p.1*Real.exp (p.2^2/2)+ei L := by simp [ei]
theorem es_cont (L : List (ℝ×ℝ)) : Continuous (es L) := by
  induction L with
  | nil => exact continuous_const
  | cons p L ih => (try simp only [es_cons,funext_iff] at *);exact (by fun_prop : Continuous fun x => p.1*Real.exp (p.2*x)).add ih |>.congr fun x => (es_cons p L x).symm
theorem es_int (L : List (ℝ×ℝ)) : Integrable (fun x => es L x*nd x) ∧ ∫ x, es L x*nd x = ei L := by
  induction L with
  | nil => simp [es,ei]
  | cons p L ih =>
    have e : (fun x => es (p::L) x*nd x) = fun x => p.1*(Real.exp (p.2*x)*nd x)+es L x*nd x := funext fun x => by rw [es_cons];ring
    have i := (exp_integrable p.2).const_mul p.1
    refine ⟨by rw [e];exact i.add ih.1,?_⟩
    rw [e,integral_add i ih.1,integral_const_mul,exp_total,ih.2,ei_cons]
theorem es_cap (L : List (ℝ×ℝ)) (h : ∀ p ∈ L, 0 ≤ p.1) : ∃ D, ∀ x, es L x ≤ D*Real.exp (x^2/8) := by
  induction L with
  | nil => exact ⟨0,fun x => by simp [es]⟩
  | cons p L ih =>
    obtain ⟨D,hD⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    refine ⟨p.1*Real.exp (2*p.2^2)+D,fun x => ?_⟩
    rw [es_cons,add_mul]
    refine add_le_add ?_ (hD x)
    rw [mul_assoc,←Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (h p (by simp))
    nlinarith only [sq_nonneg (x-4*p.2)]

theorem Wave.congr (w : Wave a F f g) (h : ∀ x, f₁ x = f x) : Wave a F f₁ g := by
  have : f₁ = f := funext h
  rwa [this]

/-! ### The mesh error -/
theorem step_big : (6.3e17:ℝ) ≤ Real.exp (2*Real.pi*(5*Real.pi/(6*y))/(0.4/y)) ∨ y = 0 := by
  rcases eq_or_ne y 0 with h|h
  · exact .inr h
  left
  have p := Real.pi_gt_d6
  have e : 2*Real.pi*(5*Real.pi/(6*y))/(0.4/y) = 25/6*Real.pi^2 := by field_simp;(try ring)
  have h₁ : (41:ℕ)*(1:ℝ) ≤ 25/6*Real.pi^2 := by push_cast;nlinarith only [p]
  have h₂ : (2.7182:ℝ) ≤ Real.exp 1 := by pexp
  rw [e]
  refine le_trans ?_ (Real.exp_le_exp.mpr h₁)
  rw [Real.exp_nat_mul]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h₂ 41)

/-- The mesh sum of an analytic function with a majorant from the list `L`. -/
theorem mesh_es (hy : 4.2 ≤ y) {L : List (ℝ×ℝ)} (hL : ∀ p ∈ L, 0 ≤ p.1) (w : Wave (5*Real.pi/(6*y)) F f g) (hg : ∀ x, g x ≤ es L x) (B₀ : 0 < ei L) (x₀ : ℝ) :
    Integrable (fun x => f x*nd x) ∧ Summable (fun n : ℤ => f (n*(0.4/y)+x₀)*nd (n*(0.4/y)+x₀)) ∧
    |0.4/y*(∑' n : ℤ, f (n*(0.4/y)+x₀)*nd (n*(0.4/y)+x₀))-∫ x, f x*nd x| ≤ 3.9e-18*ei L := by
  have y₀ : 0 < y := by linarith only [hy]
  have p₁ := Real.pi_lt_d6
  have p₀ := Real.pi_gt_d6
  have a₀ : 0 < 5*Real.pi/(6*y) := by positivity
  have a₁ : 5*Real.pi/(6*y) ≤ 0.624 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [p₁,hy]
  obtain ⟨D,hD⟩ := es_cap L hL
  have w' := w.mono hg
  have hB := (es_int L).2.le
  obtain ⟨k₁,k₂⟩ := wave_mesh w' a₀ (by linarith only [a₁]) (h:=0.4/y) (by positivity) (es_cont L) hD hB B₀ x₀
  have i := wave_int w' a₀.le (es_cont L) hD
  refine ⟨?_,k₁,k₂.trans ?_⟩
  · refine i.mono' ((w'.cont a₀.le).mul nd_cont).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (nd_pos x)]
    exact mul_le_mul_of_nonneg_right (w'.abs a₀.le x) (nd_pos x).le
  have b := (step_big (y:=y)).resolve_right y₀.ne'
  have e₁ : Real.exp ((5*Real.pi/(6*y))^2/2) ≤ 1.22 := by
    have h := pow_le_pow_left₀ a₀.le a₁ 2
    have h₁ : (5*Real.pi/(6*y))^2/2 ≤ 0.195 := by norm_num at h ⊢;linarith only [h]
    have h₂ : (0.8228:ℝ) ≤ Real.exp (-0.195) := by pexp
    have h₃ : Real.exp 0.195*Real.exp (-0.195) = 1 := by rw [←Real.exp_add];norm_num
    refine (Real.exp_le_exp.mpr h₁).trans ?_
    nlinarith only [h₂,h₃,Real.exp_pos 0.195]
  rw [div_le_iff₀ (by linarith only [b])]
  have := mul_le_mul_of_nonneg_right e₁ B₀.le
  have := mul_le_mul_of_nonneg_left b B₀.le
  nlinarith only [this,mul_le_mul_of_nonneg_right e₁ B₀.le,B₀]

/-! ### The components -/
def Sx (c₀ c₁ k₀ κ x : ℝ) : ℝ := c₀*Real.exp (-k₀*x)+c₁*Real.exp (κ*x)
theorem Sx_nonneg (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (x : ℝ) : 0 ≤ Sx c₀ c₁ k₀ κ x := by unfold Sx;positivity

theorem wave_hB (ha : 0 ≤ a) (y : ℝ) : ∃ F, Wave a F (fun x => hB (y-x))
    (fun x => 3.53*Real.exp (y/2)*Real.exp (-(1/2)*x)+(4+2*|y|)+2*(|x|+a)+3.5*Real.exp (-y)*Real.exp (1*x)) := by
  have w₁ := (Wave.const a (3.53*Real.exp (y/2))).mul (Wave.expo a (-(1/2))) ha
  have w₂ := (Wave.const a 2).mul (Wave.lin a) ha
  have w₃ := (Wave.const a (3.5*Real.exp (-y))).mul (Wave.expo a 1) ha
  refine ⟨_,(((w₁.add (Wave.const a (-4-2*y))).add w₂).add w₃).congr (fun x => ?_) |>.mono fun x => ?_⟩
  · unfold hB
    have e₁ : Real.exp ((y-x)/2) = Real.exp (y/2)*Real.exp (-(1/2)*x) := by rw [←Real.exp_add];ring_nf
    have e₂ : Real.exp (-(y-x)) = Real.exp (-y)*Real.exp (1*x) := by rw [←Real.exp_add];ring_nf
    rw [e₁,e₂];ring
  have h₁ : |(-4-2*y:ℝ)| ≤ 4+2*|y| := by
    have := abs_sub (-4:ℝ) (2*y)
    rw [abs_mul] at this
    norm_num at this ⊢
    exact this
  rw [abs_of_pos (by positivity : (0:ℝ) < 3.53*Real.exp (y/2)),abs_of_pos (by positivity : (0:ℝ) < 3.5*Real.exp (-y)),abs_two]
  linarith only [h₁]
theorem wave_hD (ha : 0 ≤ a) (y : ℝ) : ∃ F, Wave a F (fun x => hD (y-x)) (fun x => 1.765*Real.exp (-(y/2))*Real.exp (1/2*x)+2) := by
  have w₁ := (Wave.const a (1.765*Real.exp (-(y/2)))).mul (Wave.expo a (1/2)) ha
  refine ⟨_,(w₁.add (Wave.const a (-2))).congr (fun x => ?_) |>.mono fun x => ?_⟩
  · unfold hD
    have e₁ : Real.exp (-((y-x)/2)) = Real.exp (-(y/2))*Real.exp (1/2*x) := by rw [←Real.exp_add];ring_nf
    rw [e₁];ring
  rw [abs_of_pos (by positivity : (0:ℝ) < 1.765*Real.exp (-(y/2)))]
  norm_num
theorem wave_hC (ha : 0 ≤ a) (y : ℝ) : ∃ F, Wave a F (fun x => hC (y-x)) (fun x => 0.65*Real.exp (-y)*Real.exp (1*x)) := by
  have w₁ := (Wave.const a (0.65*Real.exp (-y))).mul (Wave.expo a 1) ha
  refine ⟨_,w₁.congr (fun x => ?_) |>.mono fun x => ?_⟩
  · unfold hC
    have e₁ : Real.exp (-(y-x)) = Real.exp (-y)*Real.exp (1*x) := by rw [←Real.exp_add];ring_nf
    rw [e₁];ring
  rw [abs_of_pos (by positivity : (0:ℝ) < 0.65*Real.exp (-y))]
theorem wave_hA (ha : 0 ≤ a) : ∃ F, Wave a F hA (fun x => 1.765*Real.exp (1/2*x)+2+0.65*Real.exp (-(1/2)*x)) := by
  have w₁ := (Wave.const a 1.765).mul (Wave.expo a (1/2)) ha
  have w₂ := (Wave.const a 0.65).mul (Wave.expo a (-(1/2))) ha
  refine ⟨_,((w₁.add (Wave.const a (-2))).add w₂).congr (fun x => ?_) |>.mono fun x => ?_⟩
  · unfold hA
    rw [show x/2 = 1/2*x by ring,show -(1/2*x) = -(1/2)*x by ring];ring
  norm_num [abs_of_pos]
theorem wave_Sx (ha : 0 ≤ a) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (k₀ κ : ℝ) : ∃ F, Wave a F (Sx c₀ c₁ k₀ κ) (Sx c₀ c₁ k₀ κ) := by
  have w₁ := (Wave.const a c₀).mul (Wave.expo a (-k₀)) ha
  have w₂ := (Wave.const a c₁).mul (Wave.expo a κ) ha
  refine ⟨_,(w₁.add w₂).congr (fun x => rfl) |>.mono fun x => ?_⟩
  rw [abs_of_nonneg h₀,abs_of_nonneg h₁];rfl

theorem Wave.pow (w : Wave a F f g) (ha : 0 ≤ a) : ∀ n : ℕ, ∃ F', Wave a F' (fun x => f x^n) (fun x => g x^n)
  | 0 => ⟨_,(Wave.const a 1).congr (fun x => pow_zero _) |>.mono fun x => by rw [pow_zero,abs_one]⟩
  | n+1 => by
    obtain ⟨F',w'⟩ := Wave.pow w ha n
    exact ⟨_,(w'.mul w ha).congr (fun x => pow_succ _ _) |>.mono fun x => (pow_succ _ _).ge⟩

/-! ### The square -/
def LS (w₀ w₁ k₀ κ : ℝ) : List (ℝ×ℝ) :=
  [(19202,0),(6750001,-1),(60.1,1),(0.48,2),(192*w₀,-(2*k₀)),(192*w₁,2*κ)]

theorem LS_ei {w₀ w₁ : ℝ} (h₀ : 0 ≤ w₀) (h₁ : 0 ≤ w₁) (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3) :
    0 < ei (LS w₀ w₁ k₀ κ) ∧ 3.9e-18*ei (LS w₀ w₁ k₀ κ) ≤ 4.4e-11+4.95e-8*(w₀+w₁) := by
  have e₁ : Real.exp (1/2) ≤ 1.6488 := by
    have h := num_exp (p:=0.60652) (L:=-(1/2)) 48 (by norm_num) (by norm_num) (by norm_num)
    have h' : Real.exp (1/2)*Real.exp (-(1/2)) = 1 := by rw [←Real.exp_add];norm_num
    nlinarith only [h,h',Real.exp_pos (1/2)]
  have e₂ : Real.exp 2 ≤ 7.4 := by
    have h : Real.exp 2 = Real.exp (1/2)^4 := by rw [←Real.exp_nat_mul];norm_num
    rw [h];exact (pow_le_pow_left₀ (Real.exp_pos _).le e₁ 4).trans (by norm_num)
  have e₃ : Real.exp 18 ≤ 6.6e7 := by
    have h : Real.exp 18 = Real.exp (1/2)^36 := by rw [←Real.exp_nat_mul];norm_num
    rw [h];exact (pow_le_pow_left₀ (Real.exp_pos _).le e₁ 36).trans (by norm_num)
  have q₀ : Real.exp ((-(2*k₀))^2/2) ≤ 6.6e7 := (Real.exp_le_exp.mpr (by nlinarith only [a₀,a₁])).trans e₃
  have q₁ : Real.exp ((2*κ)^2/2) ≤ 6.6e7 := (Real.exp_le_exp.mpr (by nlinarith only [b₀,b₁])).trans e₃
  have e : ei (LS w₀ w₁ k₀ κ) = 19202+6750001*Real.exp (1/2)+60.1*Real.exp (1/2)+0.48*Real.exp 2+
      192*w₀*Real.exp ((-(2*k₀))^2/2)+192*w₁*Real.exp ((2*κ)^2/2) := by
    simp only [LS,ei_cons]
    simp only [ei,List.map_nil,List.sum_nil]
    norm_num
    ring
  rw [e]
  have r₀ := mul_le_mul_of_nonneg_left q₀ h₀
  have r₁ := mul_le_mul_of_nonneg_left q₁ h₁
  constructor
  · positivity
  norm_num at r₀ r₁ e₁ e₂ ⊢
  linarith only [r₀,r₁,e₁,e₂,h₀,h₁]

theorem maj_num (hy : 4.2 ≤ y) (hy' : y ≤ 12.1) (k₀' : 0 ≤ k) (hk : k ≤ 0.0103) (a₀ : 0 ≤ a) (ha : a ≤ 1) (x : ℝ) :
    y+k*(0.65*Real.exp (-y)*Real.exp (1*x))+2*(k*(y*(3.53*Real.exp (y/2)*Real.exp (-(1/2)*x)+(4+2*|y|)+2*(|x|+a)+3.5*Real.exp (-y)*Real.exp (1*x))+
      (1.765*Real.exp (-(y/2))*Real.exp (1/2*x)+2))) ≤ 20+375*Real.exp (-(1/2)*x)+1.1*Real.exp (1/2*x)+0.1*Real.exp (1*x) := by
  have y₀ : 0 ≤ y := by linarith only [hy]
  have e₁ : Real.exp (y/2) ≤ 424.2 := by
    have h : (424.2:ℝ)⁻¹ ≤ Real.exp (-6.05) := num_exp 400 (by norm_num) (by norm_num) (by norm_num)
    rw [Real.exp_neg] at h
    exact (Real.exp_le_exp.mpr (by linarith only [hy'])).trans ((inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mp h)
  have e₂ : Real.exp (-y) ≤ 0.0151 := by
    have h : (0.0151:ℝ)⁻¹ ≤ Real.exp 4.2 := num_exp 200 (by norm_num) (by norm_num) (by norm_num)
    rw [Real.exp_neg]
    have := h.trans (Real.exp_le_exp.mpr hy)
    exact (inv_le_comm₀ (by norm_num) (Real.exp_pos _)).mp this
  have e₃ : Real.exp (-(y/2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [y₀])
  have x₁ : |x| ≤ 2*Real.exp (1/2*x)+2*Real.exp (-(1/2)*x) := by
    have h₁ := Real.add_one_le_exp (1/2*x)
    have h₂ := Real.add_one_le_exp (-(1/2)*x)
    exact abs_le.mpr ⟨by linarith only [h₂,Real.exp_pos (1/2*x)],by linarith only [h₁,Real.exp_pos (-(1/2)*x)]⟩
  have p₁ := Real.exp_pos (-(1/2)*x)
  have p₂ := Real.exp_pos (1/2*x)
  have p₃ := Real.exp_pos (1*x)
  rw [abs_of_nonneg y₀]
  have b₁ : 3.53*Real.exp (y/2)*Real.exp (-(1/2)*x) ≤ 3.53*424.2*Real.exp (-(1/2)*x) := by gcongr
  have b₂ : 3.5*Real.exp (-y)*Real.exp (1*x) ≤ 3.5*0.0151*Real.exp (1*x) := by gcongr
  have b₃ : 1.765*Real.exp (-(y/2))*Real.exp (1/2*x) ≤ 1.765*1*Real.exp (1/2*x) := by gcongr
  have b₄ : 0.65*Real.exp (-y)*Real.exp (1*x) ≤ 0.65*0.0151*Real.exp (1*x) := by gcongr
  have c₁ : y*(3.53*Real.exp (y/2)*Real.exp (-(1/2)*x)+(4+2*y)+2*(|x|+a)+3.5*Real.exp (-y)*Real.exp (1*x)) ≤
      12.1*(3.53*424.2*Real.exp (-(1/2)*x)+(4+2*12.1)+2*(2*Real.exp (1/2*x)+2*Real.exp (-(1/2)*x)+1)+3.5*0.0151*Real.exp (1*x)) :=
    (mul_le_mul_of_nonneg_left (by linarith only [b₁,b₂,x₁,ha,hy']) y₀).trans (mul_le_mul_of_nonneg_right hy' (by positivity))
  have c₂ := mul_le_mul hk (add_le_add c₁ (add_le_add_left b₃ 2)) (by positivity) (by norm_num)
  have c₃ := mul_le_mul hk b₄ (by positivity) (by norm_num)
  linarith only [c₂,c₃,hy',p₁,p₂,p₃]

theorem six_sq (p₁ p₂ p₃ p₄ p₅ p₆ : ℝ) : (p₁+p₂+p₃+p₄+p₅+p₆)^2 ≤ 6*(p₁^2+p₂^2+p₃^2+p₄^2+p₅^2+p₆^2) := by
  nlinarith only [sq_nonneg (p₁-p₂),sq_nonneg (p₁-p₃),sq_nonneg (p₁-p₄),sq_nonneg (p₁-p₅),sq_nonneg (p₁-p₆),sq_nonneg (p₂-p₃),
    sq_nonneg (p₂-p₄),sq_nonneg (p₂-p₅),sq_nonneg (p₂-p₆),sq_nonneg (p₃-p₄),sq_nonneg (p₃-p₅),sq_nonneg (p₃-p₆),sq_nonneg (p₄-p₅),
    sq_nonneg (p₄-p₆),sq_nonneg (p₅-p₆)]
theorem exp_two (c x : ℝ) : Real.exp (c*x)^2 = Real.exp (2*c*x) := by rw [←Real.exp_nat_mul];push_cast;ring_nf

theorem maj_sq (hy : 4.2 ≤ y) (hy' : y ≤ 12.1) (k₀' : 0 ≤ k) (hk : k ≤ 0.0103) (a₀ : 0 ≤ a) (ha : a ≤ 1) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (hm : m ≤ 3) (x : ℝ)
    {gA gB gH : ℝ} (hA : gA = y+k*(0.65*Real.exp (-y)*Real.exp (1*x)))
    (hB : gB = k*(Sx c₀ c₁ k₀ κ x+(y*(3.53*Real.exp (y/2)*Real.exp (-(1/2)*x)+(4+2*|y|)+2*(|x|+a)+3.5*Real.exp (-y)*Real.exp (1*x))+
      (1.765*Real.exp (-(y/2))*Real.exp (1/2*x)+2)))) (hH : gH = k*(1.765*Real.exp (1/2*x)+2+0.65*Real.exp (-(1/2)*x)))
    (l₀ : 0 ≤ l) (l₁ : l ≤ 1) :
    (2*(gA+2*gB))^2+2*(2*(gA+2*gB))*(gH*(2*(|1-l| *2^m+|l| *2^(m+1)))) ≤ es (LS ((k*c₀)^2) ((k*c₁)^2) k₀ κ) x := by
  have M := maj_num hy hy' k₀' hk a₀ ha x
  have y₀ : 0 ≤ y := by linarith only [hy]
  have M₀ : 0 ≤ gA+2*gB := by rw [hA,hB];have := Sx_nonneg (k₀:=k₀) (κ:=κ) h₀ h₁ x;positivity
  have H₀ : 0 ≤ gH := by rw [hH];positivity
  have M' : gA+2*gB ≤ 20+375*Real.exp (-(1/2)*x)+1.1*Real.exp (1/2*x)+0.1*Real.exp (1*x)+2*(k*c₀)*Real.exp (-k₀*x)+2*(k*c₁)*Real.exp (κ*x) := by
    rw [hA,hB]
    unfold Sx
    linarith only [M]
  have P : |1-l| *2^m+|l| *2^(m+1) ≤ 16 := by
    rw [abs_of_nonneg (sub_nonneg.mpr l₁),abs_of_nonneg l₀]
    have h₁ : (2:ℝ)^m ≤ 2^3 := pow_le_pow_right₀ (by norm_num) hm
    have h₂ : (0:ℝ) < 2^m := by positivity
    rw [pow_succ]
    nlinarith only [h₁,h₂,l₀,l₁]
  have P₀ : 0 ≤ |1-l| *2^m+|l| *2^(m+1) := by positivity
  have k₂ : k^2 ≤ 1.061e-4 := by have := pow_le_pow_left₀ k₀' hk 2;norm_num at this ⊢;linarith only [this]
  have E := (pow_le_pow_left₀ M₀ M' 2).trans (six_sq _ _ _ _ _ _)
  have H : gH^2 ≤ 1.061e-4*(3*(3.2*Real.exp (1*x)+4+0.43*Real.exp (-1*x))) := by
    rw [hH,mul_pow]
    refine mul_le_mul k₂ ?_ (sq_nonneg _) (by norm_num)
    have e₁' : Real.exp (1/2*x)^2 = Real.exp x := by rw [exp_two];ring_nf
    have e₂' : Real.exp (-(1/2)*x)^2 = Real.exp (-x) := by rw [exp_two];ring_nf
    rw [show (1:ℝ)*x = x by ring,show (-1:ℝ)*x = -x by ring]
    generalize Real.exp (1/2*x) = p at *
    generalize Real.exp (-(1/2)*x) = r at *
    rw [←e₁',←e₂']
    nlinarith only [sq_nonneg (1.765*p-2),sq_nonneg (1.765*p-0.65*r),sq_nonneg (2-0.65*r),sq_nonneg p,sq_nonneg r]
  have T : (2*(gA+2*gB))^2+2*(2*(gA+2*gB))*(gH*(2*(|1-l| *2^m+|l| *2^(m+1)))) ≤ 8*(gA+2*gB)^2+1024*gH^2 := by
    generalize |1-l| *2^m+|l| *2^(m+1) = p at *
    generalize gA+2*gB = N at *
    have h := mul_le_mul_of_nonneg_left P (mul_nonneg M₀ H₀)
    nlinarith only [h,sq_nonneg (N-16*gH)]
  refine T.trans ?_
  have f₁ : (375*Real.exp (-(1/2)*x))^2 = 140625*Real.exp (-1*x) := by rw [mul_pow,exp_two];norm_num
  have f₂ : (1.1*Real.exp (1/2*x))^2 = 1.21*Real.exp (1*x) := by rw [mul_pow,exp_two];norm_num
  have f₃ : (0.1*Real.exp (1*x))^2 = 0.01*Real.exp (2*x) := by rw [mul_pow,exp_two];norm_num
  have f₄ : (2*(k*c₀)*Real.exp (-k₀*x))^2 = 4*(k*c₀)^2*Real.exp (-(2*k₀)*x) := by rw [mul_pow,exp_two,mul_neg];ring
  have f₅ : (2*(k*c₁)*Real.exp (κ*x))^2 = 4*(k*c₁)^2*Real.exp (2*κ*x) := by rw [mul_pow,exp_two];ring
  rw [f₁,f₂,f₃,f₄,f₅] at E
  simp only [LS,es_cons]
  simp only [es,List.map_nil,List.sum_nil,zero_mul,Real.exp_zero]
  have p₁ := Real.exp_pos (-1*x)
  have p₂ := Real.exp_pos (1*x)
  have p₃ := Real.exp_pos (2*x)
  linarith only [E,H,p₁,p₂,p₃]

theorem wave_Sq (hy : 4.2 ≤ y) (hy' : y ≤ 12.1) (k₀' : 0 ≤ k) (hk : k ≤ 0.0103) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (hm : m ≤ 3) (l₀ : 0 ≤ l) (l₁ : l ≤ 1) (β : ℝ)
    {q : ℝ → ℝ} (hq : ∀ x, q x = 1-sig (β+y*x-y^2/2)) :
    ∃ F g, Wave (5*Real.pi/(6*y)) F (fun x => Sq (Ax k y x) (Gx k y (Sx c₀ c₁ k₀ κ x) x) (Hx k x) (q x) (qm m l (q x))) g ∧
      ∀ x, g x ≤ es (LS ((k*c₀)^2) ((k*c₁)^2) k₀ κ) x := by
  have y₀ : 0 < y := by linarith only [hy]
  have p := Real.pi_pos
  have a₀ : 0 ≤ 5*Real.pi/(6*y) := by positivity
  have a₁ : 5*Real.pi/(6*y) ≤ 1 := by rw [div_le_one (by positivity)];linarith only [hy,Real.pi_lt_d6]
  have ay : 5*Real.pi/(6*y)*|y| ≤ 5*Real.pi/6 := by rw [abs_of_pos y₀];exact le_of_eq (by field_simp;(try ring))
  have ay' : 5*Real.pi/(6*y)*|(-y)| ≤ 5*Real.pi/6 := by rwa [abs_neg]
  generalize 5*Real.pi/(6*y) = a at *
  have s₁ := Wave.sigm (β-y^2/2) ay
  have s₂ := Wave.sigm (-(β-y^2/2)) ay'
  obtain ⟨_,wC⟩ := wave_hC a₀ y
  obtain ⟨_,wB⟩ := wave_hB a₀ y
  obtain ⟨_,wD⟩ := wave_hD a₀ y
  obtain ⟨_,wA⟩ := wave_hA (a:=a) a₀
  obtain ⟨_,wS⟩ := wave_Sx a₀ h₀ h₁ k₀ κ
  obtain ⟨_,wp₁⟩ := Wave.pow s₂ a₀ m
  obtain ⟨_,wp₂⟩ := Wave.pow s₂ a₀ (m+1)
  have A := (Wave.const a y).add ((Wave.const a k).mul wC a₀)
  have G := (Wave.const a k).mul (wS.add (((Wave.const a y).mul wB a₀).add wD)) a₀
  have H := (Wave.const a k).mul wA a₀
  have P := ((Wave.const a (1-l)).mul wp₁ a₀).add ((Wave.const a l).mul wp₂ a₀)
  have V := s₁.mul (A.add (s₂.mul G a₀)) a₀
  have W := (V.mul V a₀).add (((Wave.const a 2).mul V a₀).mul (H.mul (s₂.mul P a₀) a₀) a₀)
  refine ⟨_,_,W.congr fun x => ?_,fun x => ?_⟩
  · have e₁ : sig (β-y^2/2+y*x) = 1-q x := by rw [hq];ring_nf
    have e₂ : sig (-(β-y^2/2)+-y*x) = q x := by rw [hq,←sig_neg];ring_nf
    simp only [e₁,e₂]
    unfold Sq Ax Gx Hx qm
    ring
  refine le_trans (le_of_eq ?_) (maj_sq hy hy' k₀' hk a₀ a₁ h₀ h₁ hm x rfl rfl rfl l₀ l₁)
  rw [abs_of_pos y₀,abs_of_nonneg k₀',abs_two]
  ring

/-- The mesh sum of the analytic part of the square. -/
theorem mesh_Sq (hy : 4.2 ≤ y) (hy' : y ≤ 12.1) (k₀' : 0 ≤ k) (hk : k ≤ 0.0103) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (hm : m ≤ 3) (l₀ : 0 ≤ l) (l₁ : l ≤ 1)
    (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3) (β : ℝ) {q : ℝ → ℝ} (hq : ∀ x, q x = 1-sig (β+y*x-y^2/2)) (x₀ : ℝ) {f : ℝ → ℝ}
    (hf : ∀ x, f x = Sq (Ax k y x) (Gx k y (Sx c₀ c₁ k₀ κ x) x) (Hx k x) (q x) (qm m l (q x))) :
    Integrable (fun x => f x*nd x) ∧ Summable (fun n : ℤ => f (n*(0.4/y)+x₀)*nd (n*(0.4/y)+x₀)) ∧
    |0.4/y*(∑' n : ℤ, f (n*(0.4/y)+x₀)*nd (n*(0.4/y)+x₀))-∫ x, f x*nd x| ≤ 4.4e-11+4.95e-8*((k*c₀)^2+(k*c₁)^2) := by
  obtain ⟨F,g,w,hg⟩ := wave_Sq (k₀:=k₀) (κ:=κ) hy hy' k₀' hk h₀ h₁ hm l₀ l₁ β hq
  have w := w.congr hf
  obtain ⟨e₁,e₂⟩ := LS_ei (k₀:=k₀) (κ:=κ) (sq_nonneg (k*c₀)) (sq_nonneg (k*c₁)) a₀ a₁ b₀ b₁
  obtain ⟨i,s,e⟩ := mesh_es hy (by
    intro p hp
    simp only [LS,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> first | positivity | norm_num) w hg e₁ x₀
  exact ⟨i,s,e.trans e₂⟩

end Wits.Gaussian.V14.R17
end
