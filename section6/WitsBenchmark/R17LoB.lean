/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17LoA

@[expose] public section

/-! E.17, risk tables by an analytic mesh, lower side, step 2: the half-line integral and the mesh. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.R17
set_option exponentiation.threshold 2000   -- 4.36: norm_num leaves powers above 256 as they are
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep Inward.Reach.Joint.CutData.Sweep.Light.Risk
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {Φ : Measure ℝ} {v k y r β x S s q l c a c₀ c₁ k₀ κ b : ℝ} {m : ℕ} {f g : ℝ → ℝ}

theorem Q_mills (hc : 0 < c) : TableBound.Q c ≤ nd c/c := by
  obtain ⟨i₁,e₁⟩ := closed (Ψ:=nd) (g:=fun x => x) (a:=c) nd_deriv (fun x hx => (hc.trans hx).le) nd_lim
  obtain ⟨i₂,e₂⟩ := closed (Ψ:=TableBound.Q) (g:=fun _ => 1) (a:=c) (fun x => by rw [one_mul];exact Q_nd x) (fun _ _ => zero_le_one) Q_lim
  rw [le_div_iff₀ hc,←e₁,←e₂,←integral_mul_const]
  refine setIntegral_mono_on (i₂.mul_const c) i₁ measurableSet_Ioi fun x hx => ?_
  have : c ≤ x := (mem_Ioi.mp hx).le
  rw [one_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right this (nd_pos x).le
theorem left_tail (hc : 0 < c) : IntegrableOn (fun x => Real.exp (c*x)*nd x) (Iic 0) ∧ ∫ x in Iic (0:ℝ), Real.exp (c*x)*nd x ≤ 0.398943/c := by
  refine ⟨(exp_integrable c).integrableOn,?_⟩
  obtain ⟨i,e⟩ := closed (Ψ:=fun x => Real.exp (c^2/2)*TableBound.Q (x+c)) (g:=fun x => Real.exp (-c*x)) (a:=0)
    (fun x => by
      have h := ((Q_nd (x+c)).comp x ((hasDerivAt_id' x).add_const c)).const_mul (Real.exp (c^2/2))
      have s := nd_shift (-c) x
      rw [sub_neg_eq_add,neg_sq] at s
      rw [s]
      refine HasDerivAt.congr_deriv h ?_
      ring) (fun _ _ => (Real.exp_pos _).le) (by
      have := (Q_lim.comp (tendsto_atTop_add_const_right _ c tendsto_id)).const_mul (Real.exp (c^2/2))
      rw [mul_zero] at this
      exact this)
  have n : nd = fun x => nd (-x) := by funext x;unfold nd;rw [neg_sq]
  have h : ∫ x in Iic (0:ℝ), Real.exp (c*x)*nd x = ∫ x in Ioi (0:ℝ), Real.exp (-c*x)*nd x := by
    have := integral_comp_neg_Ioi (0:ℝ) (fun x => Real.exp (c*x)*nd x)
    rw [neg_zero] at this
    rw [←this]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have : nd (-x) = nd x := (congrFun n x).symm
    simp only [this]
    ring_nf
  rw [h,e,zero_add]
  refine (mul_le_mul_of_nonneg_left (Q_mills hc) (Real.exp_pos _).le).trans ?_
  unfold nd
  rw [←mul_div_assoc,mul_left_comm,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  exact div_le_div_of_nonneg_right root_range.2 hc.le

def farL (y : ℝ) : ℝ := 6.7e-7*Real.exp (-5*(y-4.2))
theorem farL_ok (hy : 4.2 ≤ y) : y^2*(Real.exp (-(5.85*(y+1.65)))*Real.exp (5.85^2/2)) ≤ farL y := by
  obtain ⟨d,rfl⟩ : ∃ d, y = 4.2+d := ⟨y-4.2,by ring⟩
  have d₀ : 0 ≤ d := by linarith only [hy]
  have h₁ : Real.exp (-(48*0.3564)) ≤ 3.73e-8 := by
    have := big_exp (z:=1.42815) (M:=3.73e-8) (L:=0.3564) 48 (by norm_num) (by pexp) (by norm_num) (by norm_num)
    exact_mod_cast this
  have h₂ : 1+d/4.2 ≤ Real.exp (d/4.2) := by linarith only [Real.add_one_le_exp (d/4.2)]
  have h₃ : (4.2+d)^2 ≤ 17.64*Real.exp (0.85*d) := by
    have := pow_le_pow_left₀ (by positivity) h₂ 2
    rw [←Real.exp_nat_mul] at this
    have e : Real.exp ((2:ℕ)*(d/4.2)) ≤ Real.exp (0.85*d) := Real.exp_le_exp.mpr (by
      have : d/4.2 ≤ 0.25*d := (by rw [div_le_iff₀ (by norm_num)];linarith only [d₀])
      push_cast;linarith only [d₀,this])
    have : (4.2+d)^2 = 17.64*(1+d/4.2)^2 := by ring
    rw [this]
    linarith only [e,‹(1+d/4.2)^2 ≤ _›]
  have h₄ : Real.exp (-(5.85*(4.2+d+1.65)))*Real.exp (5.85^2/2) ≤ 3.73e-8*Real.exp (-5.85*d) := by
    have : Real.exp (-(5.85*(4.2+d+1.65)))*Real.exp (5.85^2/2) ≤ Real.exp (-(48*0.3564))*Real.exp (-5.85*d) := by
      rw [←Real.exp_add,←Real.exp_add];exact Real.exp_le_exp.mpr (by norm_num;linarith only [d₀])
    exact this.trans (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le)
  have h₅ := mul_le_mul h₃ h₄ (by positivity) (by positivity)
  have e : Real.exp (0.85*d)*Real.exp (-5.85*d) = Real.exp (-5*d) := by rw [←Real.exp_add];ring_nf
  unfold farL
  rw [show 4.2+d-4.2 = d by ring,←e]
  have := Real.exp_pos (0.85*d)
  have := Real.exp_pos (-5.85*d)
  have p : 0 < Real.exp (0.85*d)*Real.exp (-5.85*d) := by positivity
  linarith only [h₅,p]

theorem sig_exp (t : ℝ) : sig t ≤ Real.exp t := by
  unfold sig
  rw [inv_le_comm₀ (by positivity) (Real.exp_pos _),←Real.exp_neg]
  linarith only

/-- The half-line integral above the integral over the line. -/
theorem half_low {A B : ℝ} {N : ℝ → ℝ} (h : sharpPacket v Φ y r) (hy : 4.2 ≤ y) (hA : A ≤ 1) (hB : 0 ≤ B) (hN : ∀ x, 0 ≤ N x)
    (iM : Integrable (fun x => sig (β+y*x-y^2/2)^2*nd x)) (iN : Integrable (fun x => N x*nd x))
    (hp : ∀ x, 0 ≤ x → x ≤ y+1.65 → A*(y^2*sig (β+y*x-y^2/2)^2)-B*N x ≤ posPost Φ x) :
    A*(y^2*∫ x, sig (β+y*x-y^2/2)^2*nd x)-B*∫ x, N x*nd x ≤ halfPaid Φ+0.1994715*y*Real.exp (2*β-y^2)+farL y := by
  letI := h.1
  have y₀ : 0 < y := by linarith only [hy]
  have X₀ : 0 ≤ y+1.65 := by linarith only [hy]
  have pi := noise_iff.mp (paid_integrable h.2.1)
  let F := fun x => (A*(y^2*sig (β+y*x-y^2/2)^2)-B*N x)*nd x
  have eF : F = fun x => A*y^2*(sig (β+y*x-y^2/2)^2*nd x)-B*(N x*nd x) := by funext x;simp only [F];ring
  have iF : Integrable F := by rw [eF];exact (iM.const_mul _).sub (iN.const_mul _)
  have e₀ : ∫ x, F x = A*(y^2*∫ x, sig (β+y*x-y^2/2)^2*nd x)-B*∫ x, N x*nd x := by
    rw [eF,integral_sub (iM.const_mul _) (iN.const_mul _),integral_const_mul,integral_const_mul];ring
  have hF (x : ℝ) : F x ≤ y^2*(sig (β+y*x-y^2/2)^2*nd x) := by
    have n := (nd_pos x).le
    have s := sq_nonneg (sig (β+y*x-y^2/2))
    have h₁ : A*(y^2*sig (β+y*x-y^2/2)^2)-B*N x ≤ y^2*sig (β+y*x-y^2/2)^2 := by
      have := mul_le_mul_of_nonneg_right hA (mul_nonneg (sq_nonneg y) s)
      linarith only [this,mul_nonneg hB (hN x)]
    have := mul_le_mul_of_nonneg_right h₁ n
    simp only [F]
    linarith only [this]
  have s₁ : ∫ x, F x = (∫ x in Iic 0, F x)+((∫ x in Ioc 0 (y+1.65), F x)+∫ x in Ioi (y+1.65), F x) := by
    rw [←setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi iF.integrableOn iF.integrableOn,Ioc_union_Ioi_eq_Ioi X₀,
      ←setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi iF.integrableOn iF.integrableOn,Iic_union_Ioi,setIntegral_univ]
  have t₁ : ∫ x in Iic 0, F x ≤ 0.1994715*y*Real.exp (2*β-y^2) := by
    obtain ⟨i,e⟩ := left_tail (c:=2*y) (by positivity)
    have : ∫ x in Iic 0, F x ≤ ∫ x in Iic 0, y^2*Real.exp (2*β-y^2)*(Real.exp (2*y*x)*nd x) := by
      refine setIntegral_mono_on iF.integrableOn (i.const_mul _) measurableSet_Iic fun x _ => (hF x).trans ?_
      have h₁ := pow_le_pow_left₀ (sig_pos _).le (sig_exp (β+y*x-y^2/2)) 2
      rw [←Real.exp_nat_mul] at h₁
      have h₂ : Real.exp ((2:ℕ)*(β+y*x-y^2/2)) = Real.exp (2*β-y^2)*Real.exp (2*y*x) := by rw [←Real.exp_add];push_cast;ring_nf
      rw [h₂] at h₁
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ (nd_pos x).le) (sq_nonneg y)
      linarith only [this]
    refine this.trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left e (by positivity)).trans (le_of_eq ?_)
    field_simp;(try ring)
  have t₂ : ∫ x in Ioi (y+1.65), F x ≤ farL y := by
    have i : Integrable (fun x => y^2*Real.exp (-(5.85*(y+1.65)))*(Real.exp (5.85*x)*nd x)) := (exp_integrable _).const_mul _
    have : ∫ x in Ioi (y+1.65), F x ≤ ∫ x in Ioi (y+1.65), y^2*Real.exp (-(5.85*(y+1.65)))*(Real.exp (5.85*x)*nd x) := by
      refine setIntegral_mono_on iF.integrableOn i.integrableOn measurableSet_Ioi fun x hx => (hF x).trans ?_
      have hx : y+1.65 < x := hx
      have h₁ : sig (β+y*x-y^2/2)^2 ≤ 1 := pow_le_one₀ (sig_pos _).le (sig_lt _).le
      have h₂ : 1 ≤ Real.exp (-(5.85*(y+1.65)))*Real.exp (5.85*x) := by
        rw [←Real.exp_add];exact Real.one_le_exp (by linarith only [hx])
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h₁.trans h₂) (nd_pos x).le) (sq_nonneg y)
      linarith only [this]
    refine (this.trans (setIntegral_le_integral i (.of_forall fun x => ?_))).trans ?_
    · have := nd_pos x;positivity
    rw [integral_const_mul,exp_total,mul_assoc]
    exact farL_ok hy
  have t₃ : ∫ x in Ioc 0 (y+1.65), F x ≤ halfPaid Φ := by
    have e : halfPaid Φ = ∫ x in Ioi 0, posPost Φ x*nd x := by
      change (∫ x in Ioi 0, posPost Φ x ∂noise) = _
      exact noise_int _ measurableSet_Ioi _
    rw [e]
    refine (setIntegral_mono_on iF.integrableOn pi.integrableOn measurableSet_Ioc fun x hx => mul_le_mul_of_nonneg_right (hp x hx.1.le hx.2) (nd_pos x).le).trans ?_
    exact setIntegral_mono_set pi.integrableOn (.of_forall fun x => mul_nonneg (sq_nonneg _) (nd_pos x).le) (.of_forall fun x hx => hx.1)
  rw [←e₀,s₁]
  linarith only [t₁,t₂,t₃]

/-! ### The subtracted part in the strip -/
/-- The same as a function of the observation. -/
def Nv (k l c₀ c₁ k₀ κ : ℝ) (m : ℕ) (y β x : ℝ) : ℝ := Ns k y (Sx c₀ c₁ k₀ κ (y-x)) x (sig (β+y*x-y^2/2)) (qm m l (sig (β+y*x-y^2/2)))

def LN (C₀ C₁ k₀ κ : ℝ) : List (ℝ×ℝ) := [(100,0),(100,1/2),(6100,-(1/2)),(43,-1),(0.77,-4),(C₁,-κ),(C₀,k₀)]
theorem LN_ei {C₀ C₁ : ℝ} (h₀ : 0 ≤ C₀) (h₁ : 0 ≤ C₁) (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3) :
    0 < ei (LN C₀ C₁ k₀ κ) ∧ ei (LN C₀ C₁ k₀ κ) ≤ 9700+91*(C₀+C₁) := by
  have e₁ : Real.exp (1/8) ≤ 1.1334 := by
    have h := num_exp (p:=0.8824) (L:=-(1/8)) 48 (by norm_num) (by norm_num) (by norm_num)
    have h' : Real.exp (1/8)*Real.exp (-(1/8)) = 1 := by rw [←Real.exp_add];norm_num
    nlinarith only [h,h',Real.exp_pos (1/8)]
  have p₂ : Real.exp (1/2) ≤ 1.6503 := by
    have h : Real.exp (1/2) = Real.exp (1/8)^4 := by rw [←Real.exp_nat_mul];norm_num
    rw [h];exact (pow_le_pow_left₀ (Real.exp_pos _).le e₁ 4).trans (by norm_num)
  have f₁ : Real.exp (1/2) ≤ 1.64873 := by
    have h := num_exp (p:=0.60653) (L:=-(1/2)) 400 (by norm_num) (by norm_num) (by norm_num)
    have h' : Real.exp (1/2)*Real.exp (-(1/2)) = 1 := by rw [←Real.exp_add];norm_num
    nlinarith only [h,h',Real.exp_pos (1/2)]
  have e₈ : Real.exp 8 ≤ 2982 := by
    have h : Real.exp 8 = Real.exp (1/2)^16 := by rw [←Real.exp_nat_mul];norm_num
    rw [h];exact (pow_le_pow_left₀ (Real.exp_pos _).le f₁ 16).trans (by norm_num)
  have e₉ : Real.exp (9/2) ≤ 91 := by
    have h : Real.exp (9/2) = Real.exp (1/2)^9 := by rw [←Real.exp_nat_mul];norm_num
    rw [h];exact (pow_le_pow_left₀ (Real.exp_pos _).le f₁ 9).trans (by norm_num)
  have q₀ : Real.exp (k₀^2/2) ≤ 91 := (Real.exp_le_exp.mpr (by nlinarith only [a₀,a₁])).trans e₉
  have q₁ : Real.exp ((-κ)^2/2) ≤ 91 := (Real.exp_le_exp.mpr (by nlinarith only [b₀,b₁])).trans e₉
  have e : ei (LN C₀ C₁ k₀ κ) = 100+100*Real.exp (1/8)+6100*Real.exp (1/8)+43*Real.exp (1/2)+0.77*Real.exp 8+C₁*Real.exp ((-κ)^2/2)+C₀*Real.exp (k₀^2/2) := by
    simp only [LN,ei_cons]
    simp only [ei,List.map_nil,List.sum_nil]
    norm_num
    ring
  rw [e]
  have r₀ := mul_le_mul_of_nonneg_left q₀ h₀
  have r₁ := mul_le_mul_of_nonneg_left q₁ h₁
  constructor
  · positivity
  linarith only [r₀,r₁,e₁,f₁,e₈]

theorem majN (hy : 4.2 ≤ y) (hy' : y ≤ 12.1) (k₀' : 0 ≤ k) (hk : k ≤ 0.0103) (a₀ : 0 ≤ a) (ha : a ≤ 1) {T P : ℝ} (hT : 0 ≤ T) (P₀ : 0 ≤ P) (hP : P ≤ 16) (x : ℝ) :
    y*2*(2*2*(k*(T+y*(3.53*Real.exp (1/2*x)+4+2*(|x|+a)+3.5*Real.exp (-1*x))+(1.765*Real.exp (-(1/2)*x)+2)))+2*(k*(0.65*Real.exp (-1*x)))+
      2*(k*(1.765*Real.exp (y/2)*Real.exp (-(1/2)*x)+2+0.65*Real.exp (-(y/2))*Real.exp (1/2*x))*P)+0.0315*Real.exp (-4*x)) ≤
      100+100*Real.exp (1/2*x)+6100*Real.exp (-(1/2)*x)+43*Real.exp (-1*x)+0.77*Real.exp (-4*x)+T := by
  have y₀ : 0 ≤ y := by linarith only [hy]
  have e₁ : Real.exp (y/2) ≤ 424.2 := by
    have h : (424.2:ℝ)⁻¹ ≤ Real.exp (-6.05) := num_exp 400 (by norm_num) (by norm_num) (by norm_num)
    rw [Real.exp_neg] at h
    exact (Real.exp_le_exp.mpr (by linarith only [hy'])).trans ((inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mp h)
  have e₃ : Real.exp (-(y/2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [y₀])
  have x₁ : |x| ≤ 2*Real.exp (1/2*x)+2*Real.exp (-(1/2)*x) := by
    have h₁ := Real.add_one_le_exp (1/2*x)
    have h₂ := Real.add_one_le_exp (-(1/2)*x)
    exact abs_le.mpr ⟨by linarith only [h₂,Real.exp_pos (1/2*x)],by linarith only [h₁,Real.exp_pos (-(1/2)*x)]⟩
  have p₁ := Real.exp_pos (-(1/2)*x)
  have p₂ := Real.exp_pos (1/2*x)
  have p₃ := Real.exp_pos (-1*x)
  have p₄ := Real.exp_pos (-4*x)
  have b₁ : 1.765*Real.exp (y/2)*Real.exp (-(1/2)*x) ≤ 1.765*424.2*Real.exp (-(1/2)*x) := by gcongr
  have b₂ : 0.65*Real.exp (-(y/2))*Real.exp (1/2*x) ≤ 0.65*1*Real.exp (1/2*x) := by gcongr
  have c₁ : y*(3.53*Real.exp (1/2*x)+4+2*(|x|+a)+3.5*Real.exp (-1*x)) ≤
      12.1*(3.53*Real.exp (1/2*x)+4+2*(2*Real.exp (1/2*x)+2*Real.exp (-(1/2)*x)+1)+3.5*Real.exp (-1*x)) :=
    mul_le_mul hy' (by linarith only [x₁,ha]) (by positivity) (by norm_num)
  have c₂ := mul_le_mul hk (add_le_add (add_le_add_right c₁ T) (le_refl (1.765*Real.exp (-(1/2)*x)+2))) (by positivity) (by norm_num)
  have c₃ := mul_le_mul_of_nonneg_right hk (show 0 ≤ 0.65*Real.exp (-1*x) by positivity)
  have c₄ : k*(1.765*Real.exp (y/2)*Real.exp (-(1/2)*x)+2+0.65*Real.exp (-(y/2))*Real.exp (1/2*x))*P ≤
      0.0103*(1.765*424.2*Real.exp (-(1/2)*x)+2+0.65*1*Real.exp (1/2*x))*16 :=
    mul_le_mul (mul_le_mul hk (by linarith only [b₁,b₂]) (by positivity) (by norm_num)) hP P₀ (by positivity)
  have c₅ := mul_le_mul_of_nonneg_right (show y*2 ≤ 24.2 by linarith only [hy'])
    (show 0 ≤ 2*2*(k*(T+y*(3.53*Real.exp (1/2*x)+4+2*(|x|+a)+3.5*Real.exp (-1*x))+(1.765*Real.exp (-(1/2)*x)+2)))+2*(k*(0.65*Real.exp (-1*x)))+
      2*(k*(1.765*Real.exp (y/2)*Real.exp (-(1/2)*x)+2+0.65*Real.exp (-(y/2))*Real.exp (1/2*x))*P)+0.0315*Real.exp (-4*x) by positivity)
  refine c₅.trans ?_
  linarith only [c₂,c₃,c₄,hT,p₁,p₂,p₃,p₄]

theorem Sx_flip (c₀ c₁ k₀ κ y x : ℝ) : Sx c₀ c₁ k₀ κ (y-x) = Sx (c₁*Real.exp (κ*y)) (c₀*Real.exp (-k₀*y)) κ k₀ x := by
  unfold Sx
  have e₁ : Real.exp (-k₀*(y-x)) = Real.exp (-k₀*y)*Real.exp (k₀*x) := by rw [←Real.exp_add];ring_nf
  have e₂ : Real.exp (κ*(y-x)) = Real.exp (κ*y)*Real.exp (-κ*x) := by rw [←Real.exp_add];ring_nf
  rw [e₁,e₂];ring

theorem wave_N (hy : 4.2 ≤ y) (hy' : y ≤ 12.1) (k₀' : 0 ≤ k) (hk : k ≤ 0.0103) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (hm : m ≤ 3) (l₀ : 0 ≤ l) (l₁ : l ≤ 1) (β : ℝ) :
    ∃ F g, Wave (5*Real.pi/(6*y)) F (Nv k l c₀ c₁ k₀ κ m y β) g ∧ ∀ x, g x ≤ es (LN (c₀*Real.exp (-k₀*y)) (c₁*Real.exp (κ*y)) k₀ κ) x := by
  have y₀ : 0 < y := by linarith only [hy]
  have p := Real.pi_pos
  have a₀ : 0 ≤ 5*Real.pi/(6*y) := by positivity
  have a₁ : 5*Real.pi/(6*y) ≤ 1 := by rw [div_le_one (by positivity)];linarith only [hy,Real.pi_lt_d6]
  have ay : 5*Real.pi/(6*y)*|y| ≤ 5*Real.pi/6 := by rw [abs_of_pos y₀];exact le_of_eq (by field_simp;(try ring))
  have ay' : 5*Real.pi/(6*y)*|(-y)| ≤ 5*Real.pi/6 := by rwa [abs_neg]
  generalize 5*Real.pi/(6*y) = a at *
  have s₁ := Wave.sigm (β-y^2/2) ay
  have s₂ := Wave.sigm (-(β-y^2/2)) ay'
  have C₀ : 0 ≤ c₀*Real.exp (-k₀*y) := by positivity
  have C₁ : 0 ≤ c₁*Real.exp (κ*y) := by positivity
  obtain ⟨_,wS⟩ := wave_Sx a₀ C₁ C₀ κ k₀
  have wB := (((((Wave.const a 3.53).mul (Wave.expo a (1/2)) a₀).add (Wave.const a (-4))).add ((Wave.const a (-2)).mul (Wave.lin a) a₀))).add
    ((Wave.const a 3.5).mul (Wave.expo a (-1)) a₀)
  have wD := ((Wave.const a 1.765).mul (Wave.expo a (-(1/2))) a₀).add (Wave.const a (-2))
  have wC := (Wave.const a 0.65).mul (Wave.expo a (-1)) a₀
  have wA := (((Wave.const a (1.765*Real.exp (y/2))).mul (Wave.expo a (-(1/2))) a₀).add (Wave.const a (-2))).add
    ((Wave.const a (0.65*Real.exp (-(y/2)))).mul (Wave.expo a (1/2)) a₀)
  have wZ := (Wave.const a 0.0315).mul (Wave.expo a (-4)) a₀
  obtain ⟨_,wp₁⟩ := Wave.pow s₁ a₀ m
  obtain ⟨_,wp₂⟩ := Wave.pow s₁ a₀ (m+1)
  have P := ((Wave.const a (1-l)).mul wp₁ a₀).add ((Wave.const a l).mul wp₂ a₀)
  have G := (Wave.const a k).mul ((wS.add ((Wave.const a y).mul wB a₀)).add wD) a₀
  have W := (((Wave.const a y).mul s₁ a₀).mul (((((s₁.mul s₂ a₀).mul G a₀).add (s₂.mul ((Wave.const a k).mul wC a₀) a₀)).add
    (s₁.mul (((Wave.const a k).mul wA a₀).mul P a₀) a₀)).add wZ) a₀)
  refine ⟨_,_,W.congr fun x => ?_,fun x => ?_⟩
  · have e₁ : sig (β+y*x-y^2/2) = sig (β-y^2/2+y*x) := by ring_nf
    have e₂ : sig (-(β-y^2/2)+-y*x) = 1-sig (β-y^2/2+y*x) := by rw [←sig_neg];ring_nf
    have e₃ : Real.exp ((y-x)/2) = Real.exp (y/2)*Real.exp (-(1/2)*x) := by rw [←Real.exp_add];ring_nf
    have e₄ : Real.exp (-((y-x)/2)) = Real.exp (-(y/2))*Real.exp (1/2*x) := by rw [←Real.exp_add];ring_nf
    have e₅ : Real.exp (x/2) = Real.exp (1/2*x) := by ring_nf
    have e₆ : Real.exp (-(x/2)) = Real.exp (-(1/2)*x) := by ring_nf
    have e₇ : Real.exp (-x) = Real.exp (-1*x) := by ring_nf
    simp only [e₂]
    unfold Nv Ns Ls
    rw [e₁,Sx_flip]
    unfold hB hD hC hA Zf qm
    rw [e₃,e₄,e₅,e₆,e₇]
    ring
  have P₀ : 0 ≤ |1-l| *2^m+|l| *2^(m+1) := by positivity
  have P₁ : |1-l| *2^m+|l| *2^(m+1) ≤ 16 := by
    rw [abs_of_nonneg (sub_nonneg.mpr l₁),abs_of_nonneg l₀]
    have h₁ : (2:ℝ)^m ≤ 2^3 := pow_le_pow_right₀ (by norm_num) hm
    have h₂ : (0:ℝ) < 2^m := by positivity
    rw [pow_succ]
    nlinarith only [h₁,h₂,l₀,l₁]
  have M := majN hy hy' k₀' hk a₀ a₁ (Sx_nonneg (k₀:=κ) (κ:=k₀) C₁ C₀ x) P₀ P₁ x
  refine le_trans (le_of_eq ?_) (M.trans (le_of_eq ?_))
  · rw [abs_of_pos y₀,abs_of_nonneg k₀',abs_of_pos (show (0:ℝ) < 1.765*Real.exp (y/2) by positivity),abs_of_pos (show (0:ℝ) < 0.65*Real.exp (-(y/2)) by positivity)]
    norm_num [abs_of_pos]
  simp only [LN,es_cons]
  simp only [es,List.map_nil,List.sum_nil,zero_mul,Real.exp_zero]
  unfold Sx
  ring

/-- Mesh sums of the two parts. -/
theorem mesh_N (hy : 4.2 ≤ y) (hy' : y ≤ 12.1) (k₀' : 0 ≤ k) (hk : k ≤ 0.0103) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (hm : m ≤ 3) (l₀ : 0 ≤ l) (l₁ : l ≤ 1)
    (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3) (hc₀ : c₀ ≤ 2^16) (hc₁ : c₁*Real.exp (κ*y) ≤ 2^19) (β x₀ : ℝ) :
    Integrable (fun x => Nv k l c₀ c₁ k₀ κ m y β x*nd x) ∧ Summable (fun n : ℤ => Nv k l c₀ c₁ k₀ κ m y β (n*(0.4/y)+x₀)*nd (n*(0.4/y)+x₀)) ∧
    |0.4/y*(∑' n : ℤ, Nv k l c₀ c₁ k₀ κ m y β (n*(0.4/y)+x₀)*nd (n*(0.4/y)+x₀))-∫ x, Nv k l c₀ c₁ k₀ κ m y β x*nd x| ≤ 2.2e-10 := by
  obtain ⟨F,g,w,hg⟩ := wave_N (m:=m) (k₀:=k₀) (κ:=κ) hy hy' k₀' hk h₀ h₁ hm l₀ l₁ β
  have y₀ : 0 < y := by linarith only [hy]
  have u : Real.exp (-k₀*y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [mul_nonneg a₀ y₀.le])
  have C₀ : 0 ≤ c₀*Real.exp (-k₀*y) := by positivity
  have C₁ : 0 ≤ c₁*Real.exp (κ*y) := by positivity
  obtain ⟨e₁,e₂⟩ := LN_ei C₀ C₁ a₀ a₁ b₀ b₁
  obtain ⟨i,s,e⟩ := mesh_es hy (by
    intro p hp
    simp only [LN,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | positivity | norm_num) w hg e₁ x₀
  refine ⟨i,s,e.trans ?_⟩
  have := (mul_le_of_le_one_right h₀ u).trans hc₀
  linarith only [e₂,hc₁,this]
theorem mesh_M (hy : 4.2 ≤ y) (β x₀ : ℝ) :
    Integrable (fun x => sig (β+y*x-y^2/2)^2*nd x) ∧ Summable (fun n : ℤ => sig (β+y*(n*(0.4/y)+x₀)-y^2/2)^2*nd (n*(0.4/y)+x₀)) ∧
    |0.4/y*(∑' n : ℤ, sig (β+y*(n*(0.4/y)+x₀)-y^2/2)^2*nd (n*(0.4/y)+x₀))-∫ x, sig (β+y*x-y^2/2)^2*nd x| ≤ 1.6e-17 := by
  have y₀ : 0 < y := by linarith only [hy]
  have p := Real.pi_pos
  have a₀ : 0 ≤ 5*Real.pi/(6*y) := by positivity
  have ay : 5*Real.pi/(6*y)*|y| ≤ 5*Real.pi/6 := by rw [abs_of_pos y₀];exact le_of_eq (by field_simp;(try ring))
  have s₁ := Wave.sigm (β-y^2/2) ay
  have w := (s₁.mul s₁ a₀).congr (f₁:=fun x => sig (β+y*x-y^2/2)^2) (fun x => by beta_reduce;rw [show β+y*x-y^2/2 = β-y^2/2+y*x by ring];ring)
  obtain ⟨i,s,e⟩ := mesh_es (L:=[(4,0)]) hy (by simp) w (fun x => by simp [es];norm_num) (by simp [ei]) x₀
  refine ⟨i,s,e.trans ?_⟩
  simp [ei]
  norm_num

end Wits.Gaussian.V14.R17
end
