/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracPanel058_M
public import WitsBenchmark.PracBoundApply

@[expose] public section

/-! ### PracWayFloor -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

variable {v : Data}
theorem small_offset (hd : 0 < d) (ht : t ∈ Icc (0:ℝ) 1)
    (he : exp (d^2/2) ≤ u) (hu : u ≤ t*(1+d)) (h0 : 0 ≤ l-t*d-c)
    (h1 : u-t ≤ l-t*d-c) (z : ℝ) : c ≤ shiftDen d 1 0 l t z := by
  have h2 : likelihood d z = exp (d^2/2)*exp (d*(z-d)) := by
    rw [likelihood,← Real.exp_add]
    ring_nf
  have h3 : shiftDen d 1 0 l t z = (l-t*d)+(z-d)*(likelihood d z-t) := by
    unfold shiftDen
    ring
  rw [h3]
  rcases le_total d z with h|h
  · have h4 : t ≤ likelihood d z := ht.2.trans (Real.one_le_exp
      (by nlinarith only [mul_le_mul_of_nonneg_left h hd.le,sq_nonneg d] :
        0 ≤ d*z-d^2/2))
    linarith only [h0,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h4)]
  rcases le_total (z-d) (-1) with hy|hy
  · have h4 : likelihood d z ≤ t := by
      rw [h2]
      have h5 : (1+d)*exp (d*(z-d)) ≤ 1 := by
        apply le_trans _ (show exp d*exp (d*(z-d)) ≤ 1 by
          rw [← Real.exp_add,Real.exp_le_one_iff]
          linarith only [mul_le_mul_of_nonneg_left hy hd.le])
        exact mul_le_mul_of_nonneg_right (by rw [add_comm];exact Real.add_one_le_exp d)
          (Real.exp_pos _).le
      apply le_trans (mul_le_mul_of_nonneg_right (he.trans hu) (Real.exp_pos _).le)
      rw [mul_assoc]
      exact mul_le_of_le_one_right ht.1 h5
    linarith only [h0,mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr h4)]
  have h4 : likelihood d z ≤ u := by
    rw [h2]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr h)))).trans he

  have h6 : t ≤ u := ht.2.trans ((Real.one_le_exp (by positivity)).trans he)
  linarith only [h1,mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr h6),
    mul_le_mul_of_nonpos_left h4 (sub_nonpos.mpr h)]

theorem effort_bound (ht : 0 ≤ t) (htu : t ≤ d)
    (h : c ≤ l-t*d) (z : ℝ) : c ≤ effortDen d l t z := by
  unfold effortDen
  rcases le_total z d with hh|hh
  · linarith only [h,mul_le_mul_of_nonneg_left hh ht,
      show 0 < likelihood d z from Real.exp_pos _]
  have h1 : 1+d*(z-d) ≤ likelihood d z := by
    unfold likelihood
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith only [sq_nonneg d]
  linarith only [h,h1,mul_le_mul_of_nonneg_right htu (sub_nonneg.mpr hh)]

end Wits.Gaussian.Local.Low.Probe
end
end

/-! ### PracWayWindow -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

variable {v : Data}
theorem way_window (hf : wayGuard v n = true) (hd : d ∈ Icc (lo v) (hi v)) :
    0 < d ∧ slope v ∈ Icc (0:ℝ) 1 ∧ (∃ x, Window v x ∧ disp v x = d) ∧
      wayFloor v n = true := by
  simp only [wayGuard,Bool.and_eq_true,decide_eq_true_eq] at hf
  obtain ⟨⟨⟨hl,hp,hb,hu⟩,he⟩,⟨hn,ht⟩,hs⟩ := hf
  have hu' : (4:ℝ)*v.right^2 < 4000000000000+((v.left:ℝ)+v.right)^2 := by exact_mod_cast hu
  have h0 : 0 < lo v := by unfold lo;positivity
  have h1 : slope v ∈ Icc (0:ℝ) 1 := by
    unfold slope num
    exact ⟨by positivity,(div_le_one (by norm_num)).mpr (by exact_mod_cast ht)⟩
  refine ⟨h0.trans_le hd.1,h1,?_,hs⟩
  have hc : Continuous (disp v) := (pe_cont (delta v)).div_const _
  have h2 : disp v (-1) = lo v ∧ disp v 1 = hi v := by
    simp only [disp,lo,hi,delta,pe,Int.ofNat_eq_natCast,Int.cast_natCast,
      Nat.cast_add,Nat.cast_sub hl.le,Int.cast_add,Int.cast_sub]
    constructor <;> ring
  rw [← h2.1,← h2.2] at hd
  obtain ⟨x,hx,rfl⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hc.continuousOn hd
  rw [h2.1,h2.2] at hd
  refine ⟨x,⟨abs_le.mpr hx,?_,middle_upper _ he,?_,?_⟩,rfl⟩
  · have h3 := pow_le_pow_left₀ (h0.le.trans hd.1) hd.2 2
    unfold hi at h3
    unfold center
    linarith only [hu',h3]
  · unfold minA num;positivity
  unfold param num;positivity

end Wits.Gaussian.Local.Low.Probe
end
end
