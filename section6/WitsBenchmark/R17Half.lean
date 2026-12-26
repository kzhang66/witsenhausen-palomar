/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17UpA
public import WitsBenchmark.PracPocketQuantiles

@[expose] public section

/-! E.17, risk tables by an analytic mesh, step 6: the half-line integrals: the plateau
`∫_0^∞ hiA²`, the far terms, and the paid amount below the integral of the analytic part. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.R17
set_option exponentiation.threshold 2000   -- 4.36: norm_num leaves powers above 256 as they are
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep Inward.Reach.Joint.CutData.Sweep.Light.Risk
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {Φ : Measure ℝ} {f g : ℝ → ℝ} {a c x y s p : ℝ}

/-! ### The normal density -/
theorem noise_vol : noise = volume.withDensity (gaussianPDF 0 1) := gaussianReal_of_var_ne_zero _ one_ne_zero
theorem noise_iff : Integrable f noise ↔ Integrable (fun x => f x*nd x) := by
  rw [noise_vol,integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _) (.of_forall fun _ => gaussianPDF_lt_top)]
  refine integrable_congr (.of_forall fun x => ?_)
  simp only [toReal_gaussianPDF,smul_eq_mul,nd_pdf]
  ring
theorem noise_int (s : Set ℝ) (hs : MeasurableSet s) (f : ℝ → ℝ) : (∫ x in s, f x ∂noise) = ∫ x in s, f x*nd x := by
  rw [←integral_indicator hs,←integral_indicator hs,noise,integral_gaussianReal_eq_integral_smul one_ne_zero]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases h : x ∈ s
  · simp only [indicator_of_mem h,smul_eq_mul,nd_pdf];ring
  simp only [indicator_of_notMem h,smul_zero]

theorem nd_shift (c x : ℝ) : Real.exp (c*x)*nd x = Real.exp (c^2/2)*nd (x-c) := by
  unfold nd
  rw [mul_left_comm,mul_left_comm (Real.exp (c^2/2)),←Real.exp_add,←Real.exp_add]
  ring_nf
theorem nd_integrable : Integrable nd := by rw [nd_pdf];exact integrable_gaussianPDFReal 0 1
theorem nd_total : ∫ x, nd x = 1 := by rw [nd_pdf];exact integral_gaussianPDFReal_eq_one 0 one_ne_zero
theorem exp_integrable (c : ℝ) : Integrable (fun x => Real.exp (c*x)*nd x) := by
  simp only [nd_shift]
  exact (nd_integrable.comp_sub_right c).const_mul _
theorem exp_total (c : ℝ) : ∫ x, Real.exp (c*x)*nd x = Real.exp (c^2/2) := by
  simp only [nd_shift]
  rw [integral_const_mul,integral_sub_right_eq_self (fun x => nd x),nd_total,mul_one]

theorem nd_deriv (x : ℝ) : HasDerivAt nd (-(x*nd x)) x := by
  have := bell_deriv x
  have e : TableBound.bell = nd := by rw [nd_pdf];rfl
  rwa [e] at this
theorem Q_nd (x : ℝ) : HasDerivAt TableBound.Q (-nd x) x := by
  have := Q_deriv x
  have e : TableBound.bell = nd := by rw [nd_pdf];rfl
  rwa [e] at this

theorem xnd_le (hx : 1 ≤ x) : x*nd x ≤ 2/x := by
  unfold nd
  have h₁ := Real.add_one_le_exp (x^2/2)
  have h₂ : (√(2*Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith only [Real.pi_gt_three]))
  have h₃ : 0 < (√(2*Real.pi))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith only [Real.pi_gt_three]))
  rw [Real.exp_neg]
  have h₄ : (Real.exp (x^2/2))⁻¹ ≤ 2/x^2 := by
    rw [inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith only [h₁]
  calc _ ≤ x*(1*(2/x^2)) := mul_le_mul_of_nonneg_left (mul_le_mul h₂ h₄ (by positivity) zero_le_one) (by linarith only [hx])
    _ = _ := by field_simp;(try ring)
theorem two_div_lim : Tendsto (fun x : ℝ => 2/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
theorem xnd_lim : Tendsto (fun x => x*nd x) atTop (𝓝 0) :=
  squeeze_zero' (eventually_atTop.mpr ⟨0,fun x hx => mul_nonneg hx (nd_pos x).le⟩)
    (eventually_atTop.mpr ⟨1,fun x hx => xnd_le hx⟩) two_div_lim
theorem nd_lim : Tendsto nd atTop (𝓝 0) :=
  squeeze_zero' (.of_forall fun x => (nd_pos x).le)
    (eventually_atTop.mpr ⟨1,fun x hx => (le_mul_of_one_le_left (nd_pos x).le hx).trans (xnd_le hx)⟩) two_div_lim
theorem Q_le (hx : 1 ≤ x) : TableBound.Q x ≤ nd x := by
  have := Q_far hx
  have e : TableBound.bell = nd := by rw [nd_pdf];rfl
  rwa [e] at this
theorem Q_lim : Tendsto TableBound.Q atTop (𝓝 0) :=
  squeeze_zero' (.of_forall fun x => TableBound.Q_nn x) (eventually_atTop.mpr ⟨1,fun x hx => Q_le hx⟩) nd_lim

/-! ### Two families with closed tails -/
theorem closed {Ψ : ℝ → ℝ} (hΨ : ∀ x, HasDerivAt Ψ (-(g x*nd x)) x) (hg : ∀ x ∈ Ioi a, 0 ≤ g x) (h : Tendsto Ψ atTop (𝓝 0)) :
    IntegrableOn (fun x => g x*nd x) (Ioi a) ∧ ∫ x in Ioi a, g x*nd x = Ψ a := by
  have hd : ∀ x ∈ Ici a, HasDerivAt (fun x => -Ψ x) (g x*nd x) x := fun x _ => by
    have := (hΨ x).neg;rwa [neg_neg] at this
  have hp : ∀ x ∈ Ioi a, 0 ≤ g x*nd x := fun x hx => mul_nonneg (hg x hx) (nd_pos x).le
  have hl : Tendsto (fun x => -Ψ x) atTop (𝓝 0) := by have := h.neg;rwa [neg_zero] at this
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hl,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl];ring

def polyT (p s c a : ℝ) : ℝ := p*(a*nd a+TableBound.Q a)+s*nd a+c*TableBound.Q a
theorem poly_closed (p s c : ℝ) {a : ℝ} (h : ∀ x ∈ Ioi a, 0 ≤ p*x^2+s*x+c) :
    IntegrableOn (fun x => (p*x^2+s*x+c)*nd x) (Ioi a) ∧ ∫ x in Ioi a, (p*x^2+s*x+c)*nd x = polyT p s c a := by
  refine closed (Ψ:=polyT p s c) (fun x => ?_) h ?_
  · have h₁ := ((((hasDerivAt_id' x).fun_mul (nd_deriv x)).fun_add (Q_nd x)).const_mul p).fun_add ((nd_deriv x).const_mul s)
    have h₂ := h₁.fun_add ((Q_nd x).const_mul c)
    refine HasDerivAt.congr_deriv h₂ ?_
    (try simp only [id])
    ring
  have h₁ := (((xnd_lim.add Q_lim).const_mul p).add (nd_lim.const_mul s)).add (Q_lim.const_mul c)
  norm_num at h₁
  exact h₁

def expT (a : ℝ) : ℝ := 4*Real.exp (1/4)*TableBound.Q (a-1)-8*TableBound.Q (a-1/2)+4*TableBound.Q a
theorem exp_closed (a : ℝ) : IntegrableOn (fun x => (2*(Real.exp (x/2-1/8)-1))^2*nd x) (Ioi a) ∧
    ∫ x in Ioi a, (2*(Real.exp (x/2-1/8)-1))^2*nd x = expT a := by
  refine closed (Ψ:=expT) (fun x => ?_) (fun x _ => sq_nonneg _) ?_
  · have h₁ := ((Q_nd (x-1)).comp x ((hasDerivAt_id' x).sub_const 1)).const_mul (4*Real.exp (1/4))
    have h₂ := ((Q_nd (x-1/2)).comp x ((hasDerivAt_id' x).sub_const (1/2))).const_mul 8
    refine HasDerivAt.congr_deriv ((h₁.fun_sub h₂).fun_add ((Q_nd x).const_mul 4)) ?_
    have e₁ : Real.exp (1/4)*nd (x-1) = Real.exp (x/2-1/8)^2*nd x := by
      have := nd_shift 1 x
      have h : Real.exp (1/4) = Real.exp (-(1/4))*Real.exp (1^2/2) := by rw [←Real.exp_add];norm_num
      rw [h,mul_assoc,←this,←mul_assoc,←Real.exp_add,←Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    have e₂ : nd (x-1/2) = Real.exp (x/2-1/8)*nd x := by
      have := nd_shift (1/2) x
      have h : Real.exp (x/2-1/8) = Real.exp (-(1/8))*Real.exp (1/2*x) := by rw [←Real.exp_add];ring_nf
      rw [h,mul_assoc,this,←mul_assoc,←Real.exp_add]
      norm_num
    rw [mul_one,mul_one]
    linear_combination 8*e₂-4*e₁
  have l (d : ℝ) : Tendsto (fun x => TableBound.Q (x-d)) atTop (𝓝 0) := Q_lim.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have h₁ := (((l 1).const_mul (4*Real.exp (1/4))).sub ((l (1/2)).const_mul 8)).add (Q_lim.const_mul 4)
  norm_num at h₁
  convert h₁ using 2
  rfl

/-! ### The plateau -/
theorem hiA_cont : Continuous hiA := by unfold hiA;fun_prop
theorem hiA_low {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1.5155) : hiA x ≤ x+1/4+0.0001 := by
  refine max_le (by linarith only) ?_
  have hc := (convexOn_exp).2 (mem_univ (-(1/8):ℝ)) (mem_univ (0.63275:ℝ)) (show 0 ≤ 1-x/1.5155 by
    rw [sub_nonneg,div_le_one (by norm_num)];exact h₁) (show 0 ≤ x/1.5155 by positivity) (by ring)
  simp only [smul_eq_mul] at hc
  rw [show (1-x/1.5155)*(-(1/8))+x/1.5155*0.63275 = x/2-1/8 by ring] at hc
  have h₂ : Real.exp 0.63275 ≤ 1.8828 := by
    have h := num_exp (p:=0.531126) (L:=-0.63275) 200 (by norm_num) (by norm_num) (by norm_num)
    have h' : Real.exp 0.63275*Real.exp (-0.63275) = 1 := by rw [←Real.exp_add];norm_num
    have := Real.exp_pos 0.63275
    nlinarith only [h,h',this]
  have h₃ : 0 ≤ 1-x/1.5155 := by rw [sub_nonneg,div_le_one (by norm_num)];exact h₁
  have h₄ : 0 ≤ x/1.5155 := by positivity
  have k₁ := mul_le_mul_of_nonneg_left e8_range.2 h₃
  have k₂ := mul_le_mul_of_nonneg_left h₂ h₄
  have k₃ : x = 1.5155*(x/1.5155) := by field_simp
  generalize x/1.5155 = w at *
  linarith only [hc,k₁,k₂,k₃,h₃,h₄]
theorem hiA_high {x : ℝ} (h : 1.5155 ≤ x) : hiA x = 2*(Real.exp (x/2-1/8)-1) := by
  refine max_eq_right ?_
  have h₁ := tan_exp (z:=1.88275) (L:=0.63275) (by norm_num) (num_exp 400 (by norm_num) (by norm_num) (by norm_num)) (x/2-1/8)
  linarith only [h₁,h]

theorem quarter_exp : Real.exp (1/4) ≤ 1.284026 := by
  have h := num_exp (p:=0.7788005) (L:=-(1/4)) 48 (by norm_num) (by norm_num) (by norm_num)
  have h' : Real.exp (1/4)*Real.exp (-(1/4)) = 1 := by rw [←Real.exp_add];norm_num
  have := Real.exp_pos (1/4)
  nlinarith only [h,h',this]
theorem Q_a : TableBound.Q 0.5155 ≤ 0.303102 := by
  have ht : TableBound.upperQ 51550 ≤ 303102000000000 := by decide +kernel
  have hh := (TableBound.Q_box _).2.trans ((Int.cast_le (R:=ℝ)).mpr ht)
  rw [show TableBound.val 51550=0.5155 by norm_num [TableBound.val,TableBound.unit]] at hh
  norm_num [TableBound.P,TableBound.prec] at hh
  linarith only [hh]
theorem Q_b : 0.154933 ≤ TableBound.Q 1.0155 := by
  have ht : 154933000000000 ≤ TableBound.lowerQ 101550 := by decide +kernel
  have hh := ((Int.cast_le (R:=ℝ)).mpr ht).trans (TableBound.Q_box _).1
  rw [show TableBound.val 101550=1.0155 by norm_num [TableBound.val,TableBound.unit]] at hh
  norm_num [TableBound.P,TableBound.prec] at hh
  linarith only [hh]
theorem Q_c : TableBound.Q 1.5155 ≤ 0.064824 ∧ 0.064822 ≤ TableBound.Q 1.5155 := by
  have ht : TableBound.upperQ 151550 ≤ 64824000000000 := by decide +kernel
  have ht' : 64822000000000 ≤ TableBound.lowerQ 151550 := by decide +kernel
  have hh := (TableBound.Q_box _).2.trans ((Int.cast_le (R:=ℝ)).mpr ht)
  have hh' := ((Int.cast_le (R:=ℝ)).mpr ht').trans (TableBound.Q_box _).1
  rw [show TableBound.val 151550=1.5155 by norm_num [TableBound.val,TableBound.unit]] at hh hh'
  norm_num [TableBound.P,TableBound.prec] at hh hh'
  exact ⟨by linarith only [hh],by linarith only [hh']⟩
theorem root_range : 0.398942 ≤ (√(2*Real.pi))⁻¹ ∧ (√(2*Real.pi))⁻¹ ≤ 0.398943 := by
  have h₁ := Real.pi_gt_d6
  have h₂ := Real.pi_lt_d6
  have p : 0 < √(2*Real.pi) := Real.sqrt_pos.mpr (by linarith only [h₁])
  have e : √(2*Real.pi)^2 = 2*Real.pi := Real.sq_sqrt (by linarith only [h₁])
  constructor
  · rw [le_inv_comm₀ (by norm_num) p]
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [e];norm_num at h₂ ⊢;linarith only [h₂]
  rw [inv_le_comm₀ p (by norm_num)]
  refine le_of_sq_le_sq ?_ p.le
  rw [e];norm_num at h₁ ⊢;linarith only [h₁]

theorem plateau : IntegrableOn (fun x => hiA x^2*nd x) (Ioi 0) ∧ ∫ x in Ioi 0, hiA x^2*nd x ≤ 0.98366 := by
  obtain ⟨i₁,e₁⟩ := poly_closed 1 (1/2) (1/16) (a:=0) (fun x hx => by have : (0:ℝ) < x := hx;positivity)
  obtain ⟨i₂,e₂⟩ := poly_closed 1 (1/2) (1/16) (a:=1.5155) (fun x hx => by have : (0:ℝ) < x := lt_trans (by norm_num) (mem_Ioi.mp hx);positivity)
  obtain ⟨i₃,e₃⟩ := exp_closed 1.5155
  have u : Ioc (0:ℝ) 1.5155 ∪ Ioi 1.5155 = Ioi 0 := Ioc_union_Ioi_eq_Ioi (by norm_num)
  have j₀ : IntegrableOn (fun x => hiA x^2*nd x) (Ioc 0 1.5155) :=
    ((hiA_cont.pow 2).mul nd_cont).integrableOn_Ioc
  have j₁ : IntegrableOn (fun x => hiA x^2*nd x) (Ioi 1.5155) :=
    i₃.congr_fun (fun x hx => by simp only [hiA_high (le_of_lt hx)]) measurableSet_Ioi
  refine ⟨by rw [←u];exact j₀.union j₁,?_⟩
  rw [←u,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi j₀ j₁]
  have k₁ : ∫ x in Ioi 1.5155, hiA x^2*nd x = expT 1.5155 := by
    rw [←e₃];exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => by simp only [hiA_high (le_of_lt hx)])
  have k₂ : ∫ x in Ioc 0 1.5155, hiA x^2*nd x ≤ ∫ x in Ioc 0 1.5155, ((1*x^2+1/2*x+1/16)*nd x+0.0004*nd x) := by
    refine setIntegral_mono_on j₀ (Continuous.integrableOn_Ioc (by have := nd_cont;fun_prop)) measurableSet_Ioc fun x hx => ?_
    rw [←add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (nd_pos x).le
    have h₀ := hiA_low hx.1.le hx.2
    have h₁ : 0 ≤ hiA x := le_trans (by linarith only [hx.1]) (le_max_left _ _)
    have := pow_le_pow_left₀ h₁ h₀ 2
    nlinarith only [this,hx.1,hx.2]
  have k₃ : ∫ x in Ioc 0 1.5155, ((1*x^2+1/2*x+1/16)*nd x+0.0004*nd x) =
      (∫ x in Ioc 0 1.5155, (1*x^2+1/2*x+1/16)*nd x)+0.0004*∫ x in Ioc 0 1.5155, nd x := by
    rw [integral_add (Continuous.integrableOn_Ioc (by have := nd_cont;fun_prop)) (Continuous.integrableOn_Ioc (by have := nd_cont;fun_prop)),
      integral_const_mul]
  have k₄ : ∫ x in Ioc 0 1.5155, nd x ≤ 1/2 := by
    obtain ⟨i,e⟩ := poly_closed 0 0 1 (a:=0) (fun x _ => by norm_num)
    have e' : ∫ x in Ioi 0, nd x = 1/2 := by
      rw [show polyT 0 0 1 0 = 1/2 by unfold polyT;rw [TableBound.Q_zero];ring] at e
      rw [←e];exact integral_congr_ae (.of_forall fun x => by ring)
    rw [←e']
    exact setIntegral_mono_set nd_integrable.integrableOn (.of_forall fun x => (nd_pos x).le) (.of_forall fun x hx => hx.1)
  have k₅ := e₁
  rw [←u,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (i₁.mono_set (by rw [←u];exact subset_union_left)) i₂,e₂] at k₅
  have q₀ := TableBound.Q_zero
  have r := root_range
  have n₀ : nd 0 = (√(2*Real.pi))⁻¹ := by unfold nd;norm_num
  have n₁ : 0.12652 ≤ nd 1.5155 := by
    unfold nd
    have h := num_exp (p:=0.31714) (L:=-(1.5155^2/2)) 200 (by norm_num) (by norm_num) (by norm_num)
    have := mul_le_mul r.1 h (by norm_num) (by linarith only [r.1])
    linarith only [this]
  have m := mul_le_mul quarter_exp Q_a (TableBound.Q_nn _) (by norm_num)
  have b := Q_b
  have c := Q_c
  unfold polyT expT at *
  rw [q₀,n₀] at k₅
  rw [show (1.5155:ℝ)-1 = 0.5155 by norm_num,show (1.5155:ℝ)-1/2 = 1.0155 by norm_num] at k₁
  linarith only [k₁,k₂,k₃,k₄,k₅,n₁,m,b,c.1,c.2,r.1,r.2]

/-! ### Far terms -/
def farB (y : ℝ) : ℝ := 4.8e-5*Real.exp (-3.8*(y-4.2))
def farF (y : ℝ) : ℝ := 8*cab y/0.9949
theorem farT_eq (y x : ℝ) : farT y x = farF y*Real.exp (-(4.2*(y+1.65)))*Real.exp (4.2*x) := by
  unfold farT farF
  rw [show 4.2*(x-y-1.65) = -(4.2*(y+1.65))+4.2*x by ring,Real.exp_add];ring

theorem big_exp {z M L : ℝ} (n : ℕ) (hz : 0 < z) (h : z ≤ Real.exp L) (hM : 1/M ≤ z^n) (M₀ : 0 < M) : Real.exp (-(n*L)) ≤ M := by
  rw [Real.exp_neg,Real.exp_nat_mul]
  have := hM.trans (pow_le_pow_left₀ hz.le h n)
  rw [inv_le_comm₀ (by positivity) M₀]
  rwa [one_div] at this

theorem far_small (hy : 4.2 ≤ y) :
    (2*y+1)*(farF y*Real.exp (-(4.2*(y+1.65)))*Real.exp (4.2^2/2))+2*(farF y^2*Real.exp (-(5.88*(y+1.65)))*Real.exp (5.88^2/2))+
      polyT 4 44 121 (y+1.65) ≤ farB y := by
  obtain ⟨d,rfl⟩ : ∃ d, y = 4.2+d := ⟨y-4.2,by ring⟩
  have d₀ : 0 ≤ d := by linarith only [hy]
  have ex (c : ℝ) : 1+c*d ≤ Real.exp (c*d) := by have := Real.add_one_le_exp (c*d);linarith only [this]
  have q := Q_le (x:=4.2+d+1.65) (by linarith only [d₀])
  have p := nd_pos (4.2+d+1.65)
  have a₁ : 2*(4.2+d)+1 ≤ 9.4*Real.exp (0.215*d) := by linarith only [ex 0.215,d₀]
  have a₂ : farF (4.2+d) ≤ 17.0395*Real.exp (0.1125*d) := by
    unfold farF cab
    rw [div_le_iff₀ (by norm_num)]
    have h := ex 0.1125
    generalize Real.exp (0.1125*d) = E at h ⊢
    norm_num at h ⊢
    linarith only [h,d₀]
  have a₃ : 0 ≤ farF (4.2+d) := by unfold farF cab;positivity
  have b₁ : Real.exp (-(4.2*(4.2+d+1.65)))*Real.exp (4.2^2/2) ≤ 1.446e-7*Real.exp (-4.2*d) := by
    have := big_exp (z:=2.6761) (M:=1.446e-7) (L:=0.984375) 16 (by norm_num) (by pexp) (by norm_num) (by norm_num)
    rw [←Real.exp_add,show -(4.2*(4.2+d+1.65))+4.2^2/2 = -((16:ℕ)*0.984375)+-4.2*d by push_cast;ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  have b₂ : Real.exp (-(5.88*(4.2+d+1.65)))*Real.exp (5.88^2/2) ≤ 3.71e-8*Real.exp (-5.88*d) := by
    have := big_exp (z:=2.9137) (M:=3.71e-8) (L:=1.069425) 16 (by norm_num) (by pexp) (by norm_num) (by norm_num)
    rw [←Real.exp_add,show -(5.88*(4.2+d+1.65))+5.88^2/2 = -((16:ℕ)*1.069425)+-5.88*d by push_cast;ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  have b₃ : nd (4.2+d+1.65) ≤ 1.484e-8*Real.exp (-5.85*d) := by
    have := big_exp (z:=2.9137) (M:=3.7105e-8) (L:=1.069453125) 16 (by norm_num) (by pexp) (by norm_num) (by norm_num)
    unfold nd
    have h : Real.exp (-((4.2+d+1.65)^2/2)) ≤ 3.7105e-8*Real.exp (-5.85*d) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right this (Real.exp_pos _).le)
      rw [←Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      push_cast
      nlinarith only [sq_nonneg d]
    have := mul_le_mul root_range.2 h (Real.exp_pos _).le (by norm_num)
    refine this.trans ?_
    have := Real.exp_pos (-5.85*d)
    linarith only [this]
  have c₁ : (2*(4.2+d)+1)*(farF (4.2+d)*Real.exp (-(4.2*(4.2+d+1.65)))*Real.exp (4.2^2/2)) ≤ 2.32e-5*Real.exp (-3.8*d) := by
    have h₁ := mul_le_mul a₂ b₁ (by positivity) (by positivity)
    have h₂ := mul_le_mul a₁ h₁ (by positivity) (by positivity)
    have e : Real.exp (0.215*d)*(Real.exp (0.1125*d)*Real.exp (-4.2*d)) ≤ Real.exp (-3.8*d) := by
      rw [←Real.exp_add,←Real.exp_add];exact Real.exp_le_exp.mpr (by linarith only [d₀])
    have := Real.exp_pos (-3.8*d)
    calc _ = (2*(4.2+d)+1)*(farF (4.2+d)*(Real.exp (-(4.2*(4.2+d+1.65)))*Real.exp (4.2^2/2))) := by ring
      _ ≤ _ := h₂
      _ = 9.4*17.0395*1.446e-7*(Real.exp (0.215*d)*(Real.exp (0.1125*d)*Real.exp (-4.2*d))) := by ring
      _ ≤ 9.4*17.0395*1.446e-7*Real.exp (-3.8*d) := mul_le_mul_of_nonneg_left e (by norm_num)
      _ ≤ _ := by linarith only [this]
  have c₂ : 2*(farF (4.2+d)^2*Real.exp (-(5.88*(4.2+d+1.65)))*Real.exp (5.88^2/2)) ≤ 2.155e-5*Real.exp (-3.8*d) := by
    have h₁ := mul_le_mul (pow_le_pow_left₀ a₃ a₂ 2) b₂ (by positivity) (by positivity)
    have e : Real.exp (0.1125*d)^2*Real.exp (-5.88*d) ≤ Real.exp (-3.8*d) := by
      rw [←Real.exp_nat_mul,←Real.exp_add];exact Real.exp_le_exp.mpr (by push_cast;linarith only [d₀])
    have := Real.exp_pos (-3.8*d)
    calc _ = 2*(farF (4.2+d)^2*(Real.exp (-(5.88*(4.2+d+1.65)))*Real.exp (5.88^2/2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by norm_num)
      _ = 2*17.0395^2*3.71e-8*(Real.exp (0.1125*d)^2*Real.exp (-5.88*d)) := by ring
      _ ≤ 2*17.0395^2*3.71e-8*Real.exp (-3.8*d) := mul_le_mul_of_nonneg_left e (by norm_num)
      _ ≤ _ := by linarith only [this]
  have c₃ : polyT 4 44 121 (4.2+d+1.65) ≤ 2.9e-6*Real.exp (-3.8*d) := by
    have h₁ : polyT 4 44 121 (4.2+d+1.65) ≤ (192.4+4*d)*nd (4.2+d+1.65) := by unfold polyT;nlinarith only [q,p]
    have h₂ : 192.4+4*d ≤ 192.4*Real.exp (0.021*d) := by linarith only [ex 0.021,d₀]
    have h₃ := mul_le_mul h₂ b₃ p.le (by positivity)
    have e : Real.exp (0.021*d)*Real.exp (-5.85*d) ≤ Real.exp (-3.8*d) := by
      rw [←Real.exp_add];exact Real.exp_le_exp.mpr (by linarith only [d₀])
    have := Real.exp_pos (-3.8*d)
    calc _ ≤ _ := h₁.trans h₃
      _ = 192.4*1.484e-8*(Real.exp (0.021*d)*Real.exp (-5.85*d)) := by ring
      _ ≤ 192.4*1.484e-8*Real.exp (-3.8*d) := mul_le_mul_of_nonneg_left e (by norm_num)
      _ ≤ _ := by linarith only [this]
  unfold farB
  rw [show 4.2+d-4.2 = d by ring]
  linarith only [c₁,c₂,c₃,Real.exp_pos (-3.8*d)]

/-! ### The paid amount -/
theorem four_int {μ : Measure ℝ} {f₁ f₂ f₃ f₄ : ℝ → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    ∫ x, (f₁ x+f₂ x+f₃ x+f₄ x) ∂μ = (∫ x, f₁ x ∂μ)+(∫ x, f₂ x ∂μ)+(∫ x, f₃ x ∂μ)+∫ x, f₄ x ∂μ := by
  have a := integral_add h₁ h₂
  have b := integral_add (h₁.add h₂) h₃
  have c := integral_add ((h₁.add h₂).add h₃) h₄
  simp only [Pi.add_apply] at a b c
  rw [c,b,a]
theorem half_up {v k r β l : ℝ} {m : ℕ} {S q : ℝ → ℝ} (h : sharpPacket v Φ y r) (v₀ : 0 ≤ v) (hv : v < 2) (hk : v/(1-v/2) ≤ k) (hy : 4.2 ≤ y)
    (hr : r ≤ Real.exp β) (l₀ : 0 ≤ l) (l₁ : l ≤ 1) (S₀ : ∀ x, 0 ≤ S x)
    (hS : ∀ x, 0 ≤ x → x ≤ y+1.65 → (m+l)*hiA x-y*loB x ≤ S x) (hq : ∀ x, q x = 1-sig (β+y*x-y^2/2))
    (I : Integrable (fun x => Sq (Ax k y x) (Gx k y (S x) x) (Hx k x) (q x) (qm m l (q x))*nd x)) :
    halfPaid Φ ≤ (∫ x, Sq (Ax k y x) (Gx k y (S x) x) (Hx k x) (q x) (qm m l (q x))*nd x)+k^2*0.98366+farB y := by
  letI := h.1
  have k₀ : 0 ≤ k := le_trans (div_nonneg v₀ (by linarith only [hv])) hk
  have y₀ : 0 ≤ y := by linarith only [hy]
  have hp := noise_iff.mp (paid_integrable h.2.1)
  have X₀ : 0 ≤ y+1.65 := by linarith only [y₀]
  have F₀ : 0 ≤ farF y := by unfold farF;have := cab_pos y₀;positivity
  have q₀ (x : ℝ) : 0 ≤ q x := by rw [hq];exact (sig_co _).le
  have q₁ (x : ℝ) : q x ≤ 1 := by rw [hq];linarith only [sig_pos (β+y*x-y^2/2)]
  have s₀ (x : ℝ) : 0 ≤ Sq (Ax k y x) (Gx k y (S x) x) (Hx k x) (q x) (qm m l (q x)) :=
    Sq_nonneg (Ax_nonneg k₀ y₀ x) (Gx_nonneg k₀ hy (S₀ x) x) (Hx_nonneg k₀ x) (q₀ x) (q₁ x) (qm_range l₀ l₁ (q₀ x) (q₁ x)).1
  generalize hF : (fun x => Sq (Ax k y x) (Gx k y (S x) x) (Hx k x) (q x) (qm m l (q x))) = F
  have hF' (x : ℝ) : Sq (Ax k y x) (Gx k y (S x) x) (Hx k x) (q x) (qm m l (q x)) = F x := congrFun hF x
  simp only [hF'] at I s₀ ⊢
  have e : halfPaid Φ = (∫ x in Ioc 0 (y+1.65), posPost Φ x*nd x)+∫ x in Ioi (y+1.65), posPost Φ x*nd x := by
    change (∫ x in Ioi 0, posPost Φ x ∂noise) = _
    rw [noise_int _ measurableSet_Ioi,←Ioc_union_Ioi_eq_Ioi X₀,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hp.integrableOn hp.integrableOn]
  let g₁ := fun x => k^2*(hiA x^2*nd x)
  let g₂ := fun x => (2*y+1)*(farF y*Real.exp (-(4.2*(y+1.65))))*(Real.exp (4.2*x)*nd x)
  let g₃ := fun x => 2*(farF y^2*Real.exp (-(5.88*(y+1.65))))*(Real.exp (5.88*x)*nd x)
  have i₁ : IntegrableOn g₁ (Ioi 0) := plateau.1.const_mul _
  have i₂ : Integrable g₂ := (exp_integrable _).const_mul _
  have i₃ : Integrable g₃ := (exp_integrable _).const_mul _
  have n₁ (x : ℝ) : 0 ≤ g₁ x := by have := nd_pos x;positivity
  have n₂ (x : ℝ) : 0 ≤ g₂ x := by have := nd_pos x;positivity
  have n₃ (x : ℝ) : 0 ≤ g₃ x := by have := nd_pos x;positivity
  have w : Ioc 0 (y+1.65) ⊆ Ioi 0 := fun x hx => hx.1
  have a₁ : ∫ x in Ioc 0 (y+1.65), posPost Φ x*nd x ≤ ∫ x in Ioc 0 (y+1.65), (F x*nd x+g₁ x+g₂ x+g₃ x) := by
    refine setIntegral_mono_on hp.integrableOn (((I.integrableOn.add (i₁.mono_set w)).add i₂.integrableOn).add i₃.integrableOn) measurableSet_Ioc fun x hx => ?_
    have u := up_paid (m:=m) h v₀ hv hk hy hr hx.1.le hx.2 l₀ l₁ (S₀ x) (hS x hx.1.le hx.2) (hq x)
    rw [hF'] at u
    have u := mul_le_mul_of_nonneg_right u (nd_pos x).le
    refine u.trans ?_
    have t : farT y x^2 ≤ farF y^2*Real.exp (-(5.88*(y+1.65)))*Real.exp (5.88*x) := by
      rw [farT_eq,mul_pow,mul_pow,mul_assoc,mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      push_cast
      linarith only [hx.2]
    have t := mul_le_mul_of_nonneg_right t (nd_pos x).le
    have t' := farT_eq y x
    simp only [g₁,g₂,g₃]
    have : 2*farT y x*(y+1/2)*nd x = (2*y+1)*(farF y*Real.exp (-(4.2*(y+1.65))))*(Real.exp (4.2*x)*nd x) := by rw [t'];ring
    linarith only [t,this]
  have a₂ : ∫ x in Ioc 0 (y+1.65), (F x*nd x+g₁ x+g₂ x+g₃ x) = (∫ x in Ioc 0 (y+1.65), F x*nd x)+(∫ x in Ioc 0 (y+1.65), g₁ x)+
      (∫ x in Ioc 0 (y+1.65), g₂ x)+∫ x in Ioc 0 (y+1.65), g₃ x := by
    exact four_int I.integrableOn (i₁.mono_set w) i₂.integrableOn i₃.integrableOn
  have b₀ : ∫ x in Ioc 0 (y+1.65), F x*nd x ≤ ∫ x, F x*nd x := setIntegral_le_integral I (.of_forall fun x => mul_nonneg (s₀ x) (nd_pos x).le)
  have b₁ : ∫ x in Ioc 0 (y+1.65), g₁ x ≤ k^2*0.98366 := by
    refine (setIntegral_mono_set i₁ (.of_forall n₁) (.of_forall w)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left plateau.2 (sq_nonneg _)
  have b₂ : ∫ x in Ioc 0 (y+1.65), g₂ x ≤ (2*y+1)*(farF y*Real.exp (-(4.2*(y+1.65))))*Real.exp (4.2^2/2) := by
    refine (setIntegral_le_integral i₂ (.of_forall n₂)).trans (le_of_eq ?_)
    rw [integral_const_mul,exp_total]
  have b₃ : ∫ x in Ioc 0 (y+1.65), g₃ x ≤ 2*(farF y^2*Real.exp (-(5.88*(y+1.65))))*Real.exp (5.88^2/2) := by
    refine (setIntegral_le_integral i₃ (.of_forall n₃)).trans (le_of_eq ?_)
    rw [integral_const_mul,exp_total]
  have b₄ : ∫ x in Ioi (y+1.65), posPost Φ x*nd x ≤ polyT 4 44 121 (y+1.65) := by
    obtain ⟨i,e⟩ := poly_closed 4 44 121 (a:=y+1.65) (fun x hx => by have : 0 < x := lt_of_le_of_lt X₀ hx;positivity)
    rw [←e]
    refine setIntegral_mono_on hp.integrableOn i measurableSet_Ioi fun x hx => mul_le_mul_of_nonneg_right ?_ (nd_pos x).le
    have x₀ : 0 < x := lt_of_le_of_lt X₀ hx
    have := h.2.1 x
    rw [abs_of_pos x₀] at this
    have k₁ : max (post Φ x) 0 ≤ 2*x+11 := max_le ((le_abs_self _).trans this) (by linarith only [x₀])
    have k₂ := pow_le_pow_left₀ (le_max_right _ _) k₁ 2
    unfold posPost
    linarith only [k₂]
  have c := far_small hy
  rw [e]
  linarith only [a₁,a₂,b₀,b₁,b₂,b₃,b₄,c]

end Wits.Gaussian.V14.R17
end
