/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14PhaseEllipseCompare_M

@[expose] public section

/-! ### V14PhaseEllipseStripCost -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

def widthY (x : ℝ) := |x|+50
def bulkMax (x : ℝ) := (1+252*widthY x)/0.22
def edgeMax (x : ℝ) := 252*500*damp x/0.22
def columnMax (x : ℝ) := 2*10^12*(1+widthY x)*damp x

theorem width_min (x : ℝ) : 50 ≤ widthY x := by
  unfold widthY
  linarith only [abs_nonneg x]

theorem column_cost (x : ℝ) :
    1.33*10^8 * bulkMax x + 6*10^7 * (edgeMax x + edgeMax x) ≤ columnMax x := by
  have hw := width_min x
  have he : 1 ≤ damp x := Real.one_le_exp (by positivity)
  have hm := mul_le_mul_of_nonneg_left he
    (show 0 ≤ widthY x by linarith only [hw])
  have hn := mul_le_mul_of_nonneg_right hw (damp_pos x).le
  have hb : 0.22 * bulkMax x = 1+252*widthY x := by
    rw [bulkMax,mul_div_cancel₀ _ (by norm_num)]
  have ha : 0.22 * edgeMax x = 252*500*damp x := by
    rw [edgeMax,mul_div_cancel₀ _ (by norm_num)]
  unfold columnMax
  linarith only [hw,he,hm,hn,ha,hb]

theorem width_shift {u : ℝ} (hu : |u| ≤ 46) (x : ℝ) :
    widthY x ≤ 96+|x-u| := by
  unfold widthY
  linarith only [hu,abs_sub_abs_le_abs_sub x u]

theorem width_shift_wide {u : ℝ} (hu : |u| ≤ 47) (x : ℝ) :
    widthY x ≤ 97+|x-u| := by
  unfold widthY
  linarith only [hu,abs_sub_abs_le_abs_sub x u]

theorem damp_shift {x u r : ℝ} (hu : |u| ≤ 47) (hr : |r| ≤ 0.002)
    (hs : 0.002*|x-u| = r*(x-u)) :
    damp x * gauss (x-u) ≤ 1.25*gauss (x-(u+r)) := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at hh
  have h₁ : Real.exp 0.195 ≤ 1.25 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁
    (mul_pos norm_pos (Real.exp_pos _)).le)
  unfold gauss damp
  rw [mul_left_comm,mul_left_comm (Real.exp 0.195),←Real.exp_add,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ norm_pos.le
  apply Real.exp_le_exp.mpr
  have hw := width_shift_wide hu x
  unfold widthY at hw
  linarith only [hs,hh,hw]

theorem shifted_poly {d r : ℝ} (hr : |r| ≤ 0.002) :
    (1+|d|)*(98+|d|)*252*1.005*1.25 ≤
      2*(60000+(d-r)^2*20000) := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at h₁
  nlinarith only [h₁,sq_abs d,sq_nonneg (|d|-1),sq_nonneg (d-2*r),sq_nonneg d]

theorem strip_product_cost {x u r : ℝ} (hu : |u| ≤ 47) (hr : |r| ≤ 0.002)
    (hs : 0.002*|x-u| = r*(x-u)) :
    252*(1+|x-u|)*(gauss (x-u)*1.005)*columnMax x ≤
    4*10^12*((60000+(x-(u+r))^2*20000)*gauss (x-(u+r))) := by
  have h₁ : 0 < gauss (x-u) := mul_pos norm_pos (Real.exp_pos _)
  have h₂ : 0 < gauss (x-(u+r)) := mul_pos norm_pos (Real.exp_pos _)
  have h₃ := damp_pos x
  have hw : 1+widthY x ≤ 98+|x-u| := by linarith only [width_shift_wide hu x]
  have hp := shifted_poly (d:=x-u) hr
  rw [sub_sub] at hp
  unfold columnMax
  calc
    _ ≤ 252*(1+|x-u|)*(gauss (x-u)*1.005)*(2*10^12*(98+|x-u|)*damp x) := by
      gcongr
    _ = 2*10^12*((1+|x-u|)*(98+|x-u|)*252*1.005)*(damp x*gauss (x-u)) := by ring
    _ ≤ 2*10^12*((1+|x-u|)*(98+|x-u|)*252*1.005)*(1.25*gauss (x-(u+r))) :=
      mul_le_mul_of_nonneg_left (damp_shift hu hr hs) (by positivity)
    _ = 2*10^12*((1+|x-u|)*(98+|x-u|)*252*1.005*1.25)*gauss (x-(u+r)) := by ring
    _ ≤ 2*10^12*(2*(60000+(x-(u+r))^2*20000))*gauss (x-(u+r)) := by gcongr
    _ = _ := by ring

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/-! ### V14PhaseEllipseStripTail_T -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

theorem exp_71 : Real.exp (-71) ≤ 2/10^31 := by
  rw [Real.exp_neg,show (71:ℝ)=(71:ℕ)*1 by norm_num,Real.exp_nat_mul]
  refine (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71)
    (by linarith only [Real.exp_one_gt_d9] : (2.71:ℝ) ≤ Real.exp 1) 71)).trans ?_
  norm_num

theorem tail_decay {x d : ℝ} (hx : 57 ≤ |x|) (hd : |x|-45.01 ≤ |d|)
    (hf : unitFactor ≤ 1) :
    (60000+d^2*20000)*gauss d ≤ (8/10^25)*Real.exp (-(11*(|x|-57))) := by
  have h₀ : 11.99 ≤ |d| := by linarith only [hd,hx]
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 11.99) h₀ 2
  rw [sq_abs] at h₁
  have h₂ : 60000+d^2*20000 ≤ 4000000*Real.exp ((d^2-11.99^2)/100) := by
    linarith only [h₁,Real.add_one_le_exp ((d^2-11.99^2)/100)]
  have h₃ : (d^2-11.99^2)/100 + -(d^2/2) ≤ -71 + -(11*(|x|-57)) := by
    nlinarith only [h₀,hd,sq_nonneg (|d|-11.99),sq_abs d]
  have h₄ : gauss d ≤ Real.exp (-(d^2/2)) :=
    mul_le_of_le_one_left (Real.exp_pos _).le hf
  refine (mul_le_mul h₂ h₄ (mul_pos norm_pos (Real.exp_pos _)).le (by positivity)).trans ?_
  rw [mul_assoc,←Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₃) (by norm_num)).trans ?_
  rw [Real.exp_add,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [exp_71]) (Real.exp_pos _).le

theorem tail_base : Real.exp (-(11/125)) ≤ 0.92 := by
  rw [Real.exp_neg]
  exact (inv_anti₀ (by norm_num) (Real.add_one_le_exp (11/125))).trans (by norm_num)

def grid125 (k : ℤ) : ℝ := k/125
def retained125 := Finset.Icc (-7125:ℤ) 7125

theorem outside125 {k : ℤ} (hk : k ∉ retained125) : 57 < |grid125 k| := by
  by_contra! hh
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  unfold grid125 at hl hu
  exact hk (Finset.mem_Icc.mpr ⟨by exact_mod_cast (show (-7125:ℝ) ≤ k by linarith),
    by exact_mod_cast (show (k:ℝ) ≤ 7125 by linarith)⟩)

theorem inside125 {k : ℤ} (hk : k ∈ retained125) : |grid125 k| ≤ 57 := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
  have h₁ : (-7125:ℝ) ≤ k := by exact_mod_cast hl
  have h₂ : (k:ℝ) ≤ 7125 := by exact_mod_cast hu
  unfold grid125
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

end Ellipse

end Wits.Gaussian.V14.Phase
end
end
