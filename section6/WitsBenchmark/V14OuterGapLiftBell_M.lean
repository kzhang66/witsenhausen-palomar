/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14OuterGapLiftExp_M

@[expose] public section

/-! ### V14OuterGapLiftBell -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {l u z y : ℤ} {a : Entry} {d x m : ℝ}

theorem magnitude (hx : x ∈ Icc (q z) (q y)) :
    0 ≤ q (low z y) ∧ q (low z y) ≤ |x| ∧ |x| ≤ q (high z y) := by
  unfold low high q at *
  simp only [Int.cast_max,Int.cast_neg,Int.cast_zero]
  refine ⟨by positivity,?_,?_⟩
  · rw [div_le_iff₀ (by norm_num),max_le_iff,max_le_iff]
    exact ⟨⟨by linarith only [hx.1,le_abs_self x],by linarith only [hx.2,neg_le_abs x]⟩,
      by positivity⟩
  · rw [le_div_iff₀ (by norm_num),abs_eq_max_neg,max_mul_of_nonneg _ _ (by norm_num)]
    exact max_le (le_max_of_le_right (by linarith only [hx.2]))
      (le_max_of_le_left (by linarith only [hx.1]))

theorem density_low (hx : x ∈ Icc (q z) (q y)) :
    0.39894*ex (e (-(high z y)^2)) ≤ gaussianPDFReal 0 1 x := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (magnitude hx).2.2 2
  rw [sq_abs,q] at hh
  unfold gaussianPDFReal
  simp only [NNReal.coe_one,sub_zero,mul_one]
  refine mul_le_mul normal_low.le ((down _).trans (Real.exp_le_exp.mpr ?_))
    (positive _) (by positivity)
  push_cast;linarith only [hh]

theorem density_high (hx : x ∈ Icc (q z) (q y))
    (hp : 0 ≤ a.price)
    (hb : 39895*10^10*a.f ≤ a.price * e ((low z y)^2)) :
    gaussianPDFReal 0 1 x * amount a.f ≤ amount a.price := by
  have h₀ : 0 ≤ amount a.price := by unfold amount; positivity
  by_cases hf : 0 ≤ amount a.f
  · have hi := magnitude hx
    have hh := pow_le_pow_left₀ hi.1 hi.2.1 2
    rw [sq_abs,q] at hh
    have he : ex (e ((low z y)^2)) ≤ Real.exp (x^2/2) := by
      apply (down _).trans
      apply Real.exp_le_exp.mpr
      push_cast;linarith only [hh]
    have hm : 0.39895 * amount a.f ≤ amount a.price * ex (e ((low z y)^2)) := by
      have hh := Int.cast_le (R:=ℝ) |>.mpr hb
      push_cast at hh
      unfold amount ex
      linarith only [hh]
    unfold gaussianPDFReal
    simp only [NNReal.coe_one,sub_zero,mul_one,neg_div,Real.exp_neg]
    rw [←div_eq_mul_inv,div_mul_eq_mul_div,div_le_iff₀ (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right normal_high.le hf).trans
      (hm.trans (mul_le_mul_of_nonneg_left he h₀))
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (gaussianPDFReal_nonneg ..)
      (le_of_not_ge hf)) h₀

end Lift
end Gap

end Wits.Gaussian.V14.Outer
end
end

/-! ### V14OuterGapLiftEnvelope -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {l u z y : ℤ} {a : Entry} {d x m : ℝ}

def majorant (w b t : ℝ) :=
  1.036 * (0.047*Real.exp (0.241*w) + 0.006*t*Real.exp (w^2/2)) * Real.exp (0.241*b)

def Envelope (v m : ℝ) : Prop :=
  ∀ w b t : ℝ, 0 ≤ w → v ≤ w → 0 ≤ b → -v ≤ b → 0 ≤ t → 1 ≤ 2*t*(t-w) → m ≤ majorant w b t

theorem bandReal {A B C H w b t : ℝ} (ht : 0 ≤ t)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (he : A ≤ Real.exp (-0.241*w)) (hf : B ≤ Real.exp (-(w^2/2)))
    (hg : C ≤ Real.exp (-0.241*b))
    (hp : 0 < A*B*C)
    (hk : 1.036 * (0.047*B+0.006*t*A) ≤ H*A*B*C) :
    majorant w b t ≤ H := by
  have h₁ : Real.exp (0.241*w)*A ≤ 1 := by
    rw [neg_mul,Real.exp_neg] at he
    exact (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans (by
      rw [mul_inv_cancel₀ (Real.exp_pos _).ne'])
  have h₂ : Real.exp (w^2/2)*B ≤ 1 := by
    rw [Real.exp_neg] at hf
    exact (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le).trans (by
      rw [mul_inv_cancel₀ (Real.exp_pos _).ne'])
  have h₃ : Real.exp (0.241*b)*C ≤ 1 := by
    rw [neg_mul,Real.exp_neg] at hg
    exact (mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le).trans (by
      rw [mul_inv_cancel₀ (Real.exp_pos _).ne'])
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₃ (by positivity) (by norm_num)) hb
  have hi := mul_le_mul_of_nonneg_right (mul_le_mul h₂ h₃ (by positivity) (by norm_num))
    (mul_nonneg ht ha)
  apply le_of_mul_le_mul_right _ hp
  unfold majorant
  linarith only [hh,hi,hk]

theorem bandElement {w b t H : ℤ} (ht : 0 ≤ t)
    (hp : 0 < e (-482*w)*e (-w^2)*e (-482*b))
    (hk : 1036*(47000*e (-w^2)+6*t*e (-482*w))*10^30 ≤
      H*e (-482*w)*e (-w^2)*e (-482*b)) :
    majorant (q w) (q b) (q t) ≤ amount H := by
  apply bandReal (A:=ex (e (-482*w))) (B:=ex (e (-w^2))) (C:=ex (e (-482*b)))
    (by unfold q;positivity) (positive _) (positive _) (positive _)
  · apply (down _).trans; unfold q;push_cast; exact le_of_eq (by congr 1;ring)
  · apply (down _).trans; unfold q;push_cast; exact le_of_eq (by congr 1;ring)
  · apply (down _).trans; unfold q;push_cast; exact le_of_eq (by congr 1;ring)
  · have h := Int.cast_lt (R:=ℝ) |>.mpr hp
    push_cast at h
    unfold ex
    linarith only [h]
  · have h := Int.cast_le (R:=ℝ) |>.mpr hk
    push_cast at h
    unfold amount ex q
    linarith only [h]

theorem band_ok (hd : d ∈ Icc (q l) (q u)) (hx : x ∈ Icc (q z) (q y))
    (hm : Envelope (d+x) m) (hh : band l u z y a = true) :
    m ≤ amount a.h := by
  simp only [band,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨ht,_⟩,hw⟩,hp⟩,hk⟩ := hh
  refine le_trans (hm _ _ _ ?_ ?_ ?_ ?_ ?_ ?_) (bandElement ht hp hk)
  · unfold q;positivity
  · have h := Int.cast_le (R:=ℝ) |>.mpr (le_max_left (y+u) 0)
    push_cast at h
    unfold q at hd hx ⊢
    push_cast
    linarith only [hd.2,hx.2,h]
  · unfold q;positivity
  · have h := Int.cast_le (R:=ℝ) |>.mpr (le_max_left (-(z+l)) 0)
    push_cast at h
    unfold q at hd hx ⊢
    push_cast
    linarith only [hd.1,hx.1,h]
  · unfold q;positivity
  · have h := Int.cast_le (R:=ℝ) |>.mpr hw
    push_cast at h
    unfold q
    push_cast
    linarith only [h]

end Lift
end Gap

end Wits.Gaussian.V14.Outer
end
end
