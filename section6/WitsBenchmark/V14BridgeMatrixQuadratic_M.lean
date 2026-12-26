/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14BridgeMatrixTangent

@[expose] public section

/-! ### V14BridgeMatrixQuadratic -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Packet
namespace Signal
variable {w : Window} {v M l : ℝ}

def linear (w : Window) (l x v : ℝ) :=
  0.08 * (v-x) + ∫ y in w.zone, slope w l v y

def factor (M : ℝ) := (1.04:ℝ) + M^2/2 + 2*M*1.001

theorem swing (hw : Allowed w v M) (hl : 0 ≤ l) (x h : ℝ) (ha : |h| ≤ 0.001) :
    testPrice true w l x (v+h) ≤
      testPrice true w l x v + h * linear w l x v + h^2*factor M := by
  obtain ⟨hi,hs⟩ := smooth_integrals hw hl
  obtain ⟨hr,he⟩ := remainder_mass M v h
  have hn := remainder_pos hw.size v h
  have hc : IntegrableOn (fun y => proxy true w.density w.upper l v y + h*slope w l v y)
      w.zone := hi.add (hs.const_mul _)
  have hq : (∫ y in w.zone, proxy true w.density w.upper l (v+h) y) ≤
      ∫ y in w.zone, (proxy true w.density w.upper l v y + h*slope w l v y) +
        remainder M v h y := by
    refine integral_mono_of_nonneg ?_ (hc.add hr.integrableOn) ?_
    · filter_upwards [ae_restrict_mem hw.zone] with y hy
      have hp := phi_pos (v+h) y
      exact mul_nonneg (fraction hp hp (hw.pos y hy) hl).1 (sq_nonneg _)
    filter_upwards [ae_restrict_mem hw.zone] with y hy
    exact point_upper (hw.pos y hy) hl (hw.span y hy) h y
  rw [integral_add hc hr.integrableOn,integral_add hi (hs.const_mul _),integral_const_mul] at hq
  have hh := (setIntegral_le_integral (s:=w.zone) hr (.of_forall hn)).trans_eq he
  have h₀ : classical.k = 0.2 := by norm_num [classical]
  unfold testPrice linear factor
  rw [h₀]
  linarith only [hq,hh,mul_le_mul_of_nonneg_left ha (mul_nonneg hw.size (sq_nonneg h))]

def blend (t a b : ℝ) := (1-t)*a+t*b

theorem interpolate {a b t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 ≤ b-a)
    (hb : b-a ≤ 0.001) (hw : Allowed w (blend t a b) M) (hl : 0 ≤ l) (x : ℝ) :
    blend t (testPrice true w l x a) (testPrice true w l x b) ≤
      testPrice true w l x (blend t a b) + (0.001^2/4)*factor M := by
  let v := blend t a b
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have h₁ : |a-v| ≤ 0.001 := by
    rw [show a-v=-(t*(b-a)) by unfold v blend;ring,abs_neg,abs_of_nonneg (mul_nonneg ht.1 ha)]
    exact (mul_le_of_le_one_left ha ht.2).trans hb
  have h₂ : |b-v| ≤ 0.001 := by
    rw [show b-v=(1-t)*(b-a) by unfold v blend;ring,abs_of_nonneg (mul_nonneg ht' ha)]
    exact (mul_le_of_le_one_left ha (sub_le_self _ ht.1)).trans hb
  have H := hw.size
  have hf : 0 ≤ factor M := by unfold factor;positivity
  have hs := swing hw hl x (a-v) h₁
  have hu := swing hw hl x (b-v) h₂
  change testPrice true w l x (v+(a-v)) ≤ _ at hs
  change testPrice true w l x (v+(b-v)) ≤ _ at hu
  rw [add_sub_cancel] at hs hu
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hs ht')
    (mul_le_mul_of_nonneg_left hu ht.1)) ?_
  have hq : t*(1-t)*(b-a)^2 ≤ 0.001^2/4 := by
    apply le_trans (mul_le_mul_of_nonneg_right (show t*(1-t) ≤ 1/4 by
      nlinarith only [sq_nonneg (t-1/2)]) (sq_nonneg (b-a)))
    linarith only [pow_le_pow_left₀ ha hb 2]
  unfold v blend
  linarith only [mul_le_mul_of_nonneg_right hq hf]
end Signal
end Wits.Gaussian.V14.RayProof
end
end

/-! ### V14BridgeMatrixSpan -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Packet
namespace Signal

theorem near_pos (y : ℝ) : 0 ≤ nearDensity y := by
  unfold nearDensity
  split
  · exact mul_nonneg (by norm_num) (phi_pos _ _).le
  exact le_rfl

theorem mean_low (i : Bool) (y : ℝ) : 35.96 ≤ upperMean (rates i) y := by
  obtain ⟨_,hm,hb,_,_,hh,hg⟩ := rates_ok i
  have hn : 0 < farUpper (rates i) y := mul_pos (mul_pos hb hm) (phi_pos _ _)
  unfold upperMean
  split
  · rw [le_sub_comm,div_le_iff₀ (add_pos_of_nonneg_of_pos (near_pos _) hn)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hn.le) (sub_nonneg.mpr hh)
  split
  · exact hh
  exact hh.trans hg

theorem mass_meas : Measurable nearDensity := by
  unfold nearDensity
  apply Measurable.ite measurableSet_Iic
  · unfold φ gaussianPDFReal
    fun_prop
  exact measurable_const

theorem body_meas (a : Params) :
    Measurable (lowerDensity a) ∧ Measurable (upperMean a) := by
  have hn := mass_meas
  constructor
  · unfold lowerDensity φ gaussianPDFReal
    fun_prop
  unfold upperMean
  apply Measurable.ite measurableSet_Iio
  · unfold farUpper φ gaussianPDFReal
    fun_prop
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem low_allowed (i : Bool) {v : ℝ} (hv : v ≤ 49.5) :
    Allowed (lowWindow i) v 13.54 := by
  obtain ⟨hp,hb⟩ := body_meas (rates i)
  refine ⟨measurableSet_Icc,hp,hb,?_,?_,by norm_num⟩
  · intro y _
    exact add_pos_of_pos_of_nonneg (mul_pos (rates_ok i).1
      (lt_min (phi_pos _ _) (phi_pos _ _))) (near_pos _)
  intro y _
  refine max_le (by norm_num) ?_
  change v - upperMean (rates i) y ≤ _
  linarith only [hv,mean_low i y]

theorem high_allowed (i : Bool) {v : ℝ} (hv : v ≤ 59) :
    Allowed (highWindow i) v 14.388 := by
  refine ⟨measurableSet_Icc,?_,measurable_const,fun y _ =>
    mul_pos (rates_ok i).1 (phi_pos _ _),?_,by norm_num⟩
  · simp only [highWindow,φ,gaussianPDFReal]
    fun_prop
  intro y _
  refine max_le (by norm_num) ?_
  change v - (rates i).G ≤ _
  have hh : 44.612 ≤ (rates i).G := by cases i <;> norm_num [rates]
  linarith only [hv,hh]
end Signal
end Wits.Gaussian.V14.RayProof
end
end
