/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracFloor

@[expose] public section

/-! ### PracBill -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem major_formula (hd : 0 < d) (hb : d ≤ b) (hw : w ≤ 1)
    (hc : c=1/2+q*w) (hx : x=z-d/2) (hw' : ladder z=w)
    (hl : 0 ≤ l) (hu : l ≤ |x|) (ht : |x| ≤ H)
    (hs : 0 ≤ a) (hs' : a ≤ G (d*x)) (hf : F (d*x) ≤ t)
    (hj : 0 < (1-w)+b^2*(l^2*a-c)) :
    0 < penalty d q z ∧ quotient d q z ≤
      b^2*H^2*t^2/((1-w)+b^2*(l^2*a-c)) := by
  have hg := G_nn (d*x)
  have hk := F_nn (d*x)
  have he : likelihood d z=exp (d*x) := by rw [likelihood,hx];ring_nf
  have hh : penalty d q z=1-w+d^2*(x^2*G (d*x)-c) := by
    rw [penalty,hw',he,hc]
    have hj' := G_eq (d*x)
    have hv : d*x=d*z-d^2/2 := by rw [hx]; ring
    linarith only [hj',hv]
  have hsx : l^2*a ≤ x^2*G (d*x) := by
    have hp := pow_le_pow_left₀ hl hu 2
    rw [sq_abs] at hp
    exact mul_le_mul hp hs' hs (sq_nonneg _)
  have hi : d^2*((1-w)+b^2*(l^2*a-c)) ≤ b^2*penalty d q z := by
    rw [hh]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le hb 2) (sub_nonneg.mpr hw),
      mul_le_mul_of_nonneg_left hsx (mul_nonneg (sq_nonneg b) (sq_nonneg d))]
  have hp : 0 < penalty d q z :=
    pos_of_mul_pos_right ((mul_pos (sq_pos_of_pos hd) hj).trans_le hi) (sq_nonneg _)
  refine ⟨hp,?_⟩
  have hv := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hv
  have ht' := mul_le_mul hv (pow_le_pow_left₀ hk hf 2) (sq_nonneg _) (sq_nonneg _)
  rw [quotient,he,← F_eq,mul_pow,mul_pow,div_le_div_iff₀ hp hj]
  linarith only [mul_le_mul_of_nonneg_right hi (mul_nonneg (sq_nonneg H) (sq_nonneg t)),
    mul_le_mul_of_nonneg_left ht' (mul_nonneg (sq_nonneg d) hj.le)]

theorem front_eq (b w l s : ℕ) (hw : w ≤ 100) :
    (front b w l s:ℝ) =
    (mesh:ℝ)^2*twice^2*scale*((1-w/100:ℝ)+((b:ℝ)/mesh)^2*
      (((l:ℝ)/twice)^2*((s:ℝ)/scale))) := by
  rw [front,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hw]
  norm_num [mesh,twice,scale]
  ring

theorem back_eq (b q w : ℕ) :
    (back b q w:ℝ) =
    (mesh:ℝ)^2*twice^2*scale*((b:ℝ)/mesh)^2*(1/2+((q:ℝ)/100)*(w/100)) := by
  norm_num [back,mesh,twice,scale]
  ring

end Wits.Gaussian.Local.Low.GridBound
end
end

/-! ### PracSecond -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem second_upper {u : ℕ} (hu : 0 < (u:ℝ)) :
    (((below u*base-(base+u)*unit)*base*scale/(unit*u^2):ℕ):ℝ)/scale ≤ G ((u:ℝ)/base) := by
  have hb := base_pos
  have hs := scale_pos
  have ho := unit_pos
  have hr := round_down ((below u*base-(base+u)*unit)*base*scale) (unit*u^2)
  have he := G_eq ((u:ℝ)/base)
  field_simp [hb.ne'] at he
  have hg := G_nn ((u:ℝ)/base)
  have hx : (((below u*base-(base+u)*unit:ℕ)):ℝ)*base ≤
      unit*(u:ℝ)^2*G ((u:ℝ)/base) := by
    rw [← le_div_iff₀ hb]
    apply trim_down (by positivity)
    rw [le_div_iff₀ hb]
    push_cast
    apply le_of_mul_le_mul_right _ hb
    linarith only [mul_le_mul_of_nonneg_right (low_pow u) (pow_nonneg hb.le 3),
      congrArg (fun x : ℝ => x*(unit*base)) he]
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow] at hr
  rw [div_le_iff₀ hs]
  apply le_of_mul_le_mul_left _ (mul_pos ho (sq_pos_of_pos hu))
  linarith only [hr,mul_le_mul_of_nonneg_right hx hs.le]

theorem second_lower {u : ℕ} (hu : 0 < (u:ℝ)) :
    (((before u*base+u*unit-base*unit)*base*scale/(unit*u^2):ℕ):ℝ)/scale ≤ G (-((u:ℝ)/base)) := by
  have hb := base_pos
  have hs := scale_pos
  have ho := unit_pos
  have hr := round_down ((before u*base+u*unit-base*unit)*base*scale) (unit*u^2)
  have he := G_eq (-((u:ℝ)/base))
  rw [neg_sq,sub_neg_eq_add] at he
  field_simp [hb.ne'] at he
  try simp only [neg_div] at he
  have hg := G_nn (-((u:ℝ)/base))
  have hx : (((before u*base+u*unit-base*unit:ℕ)):ℝ)*base ≤
      unit*(u:ℝ)^2*G (-((u:ℝ)/base)) := by
    rw [← le_div_iff₀ hb]
    apply trim_down (by positivity)
    rw [le_div_iff₀ hb]
    push_cast
    apply le_of_mul_le_mul_right _ hb
    linarith only [mul_le_mul_of_nonneg_right (before_pow u) (pow_nonneg hb.le 3),
      congrArg (fun x : ℝ => x*(unit*base)) he]
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow] at hr
  rw [div_le_iff₀ hs]
  apply le_of_mul_le_mul_left _ (mul_pos ho (sq_pos_of_pos hu))
  linarith only [hr,mul_le_mul_of_nonneg_right hx hs.le]

theorem first_valid {i j : ℕ} (hb : (i:ℝ)-j ≤ arg)
    (hx : x ≤ ((i:ℝ)-j)/base) : F x ≤ (first i j:ℝ)/scale := by
  apply le_trans (F_mono hx)
  unfold first
  split
  next h =>
    rw [← Nat.cast_sub h.le]
    rw [← Nat.cast_sub h.le] at hb
    exact first_upper (by exact_mod_cast Nat.sub_pos_of_lt h) (by exact_mod_cast hb)
  split
  next h =>
    rw [← neg_sub,← Nat.cast_sub h.le,neg_div]
    exact first_lower (by exact_mod_cast Nat.sub_pos_of_lt h)
  have : i=j := by omega
  rw [this,sub_self,zero_div,F_base,div_self scale_pos.ne']

theorem second_valid {i j : ℕ} (hx : ((i:ℝ)-j)/base ≤ x) :
    (second i j:ℝ)/scale ≤ G x := by
  refine le_trans ?_ (G_mono hx)
  unfold second
  split
  next h =>
    rw [← Nat.cast_sub h.le]
    exact second_upper (by exact_mod_cast Nat.sub_pos_of_lt h)
  split
  next h =>
    rw [← neg_sub,← Nat.cast_sub h.le,neg_div]
    exact second_lower (by exact_mod_cast Nat.sub_pos_of_lt h)
  have : i=j := by omega
  rw [this,sub_self,zero_div,G_base]
  norm_num [scale]

end Wits.Gaussian.Local.Low.GridBound
end
end
