/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EQ

@[expose] public section

set_option maxHeartbeats 4000000
set_option autoImplicit false
/-! Endpoint matrix, part 8: the test side of one node. -/
open Finset
namespace Wits.Gaussian.V14.Red.EP
open B3
noncomputable section
theorem tri {T g κ L L' f f' η β k ρ F : ℝ} (hg : 0 ≤ g) (hκ : 0 ≤ κ) (hT : |T-g*κ| ≤ η*(g*κ)) (hη : 0 ≤ η)
    (hL : |L-L'| ≤ β) (hL' : |L'| ≤ k) (hf : |f-f'| ≤ ρ) (hF : |f| ≤ F) :
    |T*L*f-g*(κ*(L'*f'))| ≤ g*(κ*(k*ρ+(η*(k+β)+β)*F)) := by
  have hβ : 0 ≤ β := (abs_nonneg _).trans hL
  have hk : 0 ≤ k := (abs_nonneg _).trans hL'
  have hF0 : 0 ≤ F := (abs_nonneg _).trans hF
  have h₁ : |L| ≤ k+β := by have := abs_add_le (L-L') L'; rw [sub_add_cancel] at this; linarith
  rw [show T*L*f-g*(κ*(L'*f')) = (T-g*κ)*L*f+(g*κ*((L-L')*f)+g*κ*(L'*(f-f'))) by ring]
  refine (abs_add_le _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans ?_)
  have hgk : 0 ≤ g*κ := mul_nonneg hg hκ
  have e₁ : |(T-g*κ)*L*f| ≤ η*(g*κ)*(k+β)*F := by rw [abs_mul,abs_mul]; gcongr
  have e₂ : |g*κ*((L-L')*f)| ≤ g*κ*(β*F) := by rw [abs_mul,abs_of_nonneg hgk,abs_mul]; gcongr
  have e₃ : |g*κ*(L'*(f-f'))| ≤ g*κ*(k*ρ) := by rw [abs_mul,abs_of_nonneg hgk,abs_mul]; gcongr
  refine (add_le_add e₁ (add_le_add e₂ e₃)).trans (le_of_eq (by ring))
theorem shr_up (x : ℕ) : (x:ℝ) ≤ ((shr x:ℕ):ℝ)*S+S := (shr_le x).2
/-- one row of radii: `F` is the ball of the functional `f`, `V` the rounded product of the balls of `ν` and `f` -/
theorem row_ok {T g κ L L' f v' q : ℝ} {kp kf be et : ℕ} {F : B3} (hg : 0 ≤ g) (hκ : 0 ≤ κ) (hT : |T-g*κ| ≤ et/S*(g*κ))
    (hk : κ*S ≤ kp) (hL : |L-L'| *S ≤ be) (hL' : |L'| *S ≤ kf) (hf : F.Holds f) (hv : |v'-L'*(F.c/S)| *S ≤ q) (hq : q ≤ 64) :
    |T*L*f-g*(κ*v')| ≤ g*(((kbN kp kf:ℕ):ℝ)*F.r+(rkN kp kf be et:ℕ)*(mag F:ℕ)+64*kp)/S^2 := by
  have hS := S_pos
  have hq0 : 0 ≤ q := le_trans (by positivity) hv
  have h₁ := tri (f':=F.c/S) (η:=et/S) (β:=be/S) (k:=kf/S) (ρ:=F.r/S) (F:=(mag F:ℕ)/S) hg hκ hT (by positivity)
    (by rwa [le_div_iff₀ hS]) (by rwa [le_div_iff₀ hS])
    (by rw [show f-F.c/S = (f*S-F.c)/S by field_simp,abs_div,abs_of_pos hS]; exact div_le_div_of_nonneg_right hf hS.le)
    (by rw [le_div_iff₀ hS]; exact mag_ok hf)
  have h₂ : |g*(κ*(L'*(F.c/S)))-g*(κ*v')| ≤ g*(κ*(q/S)) := by
    rw [← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_nonneg hg,abs_of_nonneg hκ,abs_sub_comm]
    gcongr; rwa [le_div_iff₀ hS]
  have h₃ := (abs_sub_le (T*L*f) (g*(κ*(L'*(F.c/S)))) (g*(κ*v'))).trans (add_le_add h₁ h₂)
  refine h₃.trans ?_
  rw [← mul_add,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hg
  rw [← mul_add,le_div_iff₀ (by positivity)]
  have b₁ := shr_up (Nat.mul kp kf)
  have b₂ := shr_up (Nat.mul et (Nat.add kf be))
  have b₃ := shr_up (Nat.mul kp (Nat.add (Nat.add (shr (Nat.mul et (Nat.add kf be))) 1) be))
  unfold kbN rkN
  set a₂ := shr (Nat.mul et (Nat.add kf be))
  set a₃ := shr (Nat.mul kp (Nat.add (Nat.add a₂ 1) be))
  set a₁ := shr (Nat.mul kp kf)
  push_cast [Nat.add_eq,Nat.mul_eq] at b₁ b₂ b₃ ⊢
  have hkS : 0 ≤ κ*S := by positivity
  have hr : (0:ℝ) ≤ F.r := Nat.cast_nonneg _
  have hm : (0:ℝ) ≤ (mag F:ℕ) := Nat.cast_nonneg _
  have e : κ*((kf:ℝ)/S*(F.r/S)+((et:ℝ)/S*(kf/S+be/S)+be/S)*((mag F:ℕ)/S)+q/S)*S^2 =
      κ*S*(kf*(F.r:ℝ))/S+κ*S*(((et:ℝ)*(kf+be)/S+be)*(mag F:ℕ))/S+κ*S*q := by field_simp; (try ring)
  rw [e]
  have c₁ : κ*S*(kf*(F.r:ℝ))/S ≤ (a₁+1)*F.r := by
    rw [div_le_iff₀ hS]
    calc κ*S*(kf*(F.r:ℝ)) ≤ kp*(kf*F.r) := by gcongr
      _ = (kp*kf)*F.r := by ring
      _ ≤ (a₁*S+S)*F.r := by gcongr
      _ = _ := by ring
  have c₂ : κ*S*(((et:ℝ)*(kf+be)/S+be)*(mag F:ℕ))/S ≤ (a₃+1)*(mag F:ℕ) := by
    rw [div_le_iff₀ hS]
    have : (et:ℝ)*(kf+be)/S ≤ a₂+1 := by rw [div_le_iff₀ hS]; linarith
    calc κ*S*(((et:ℝ)*(kf+be)/S+be)*(mag F:ℕ)) ≤ kp*((a₂+1+be)*(mag F:ℕ)) := by gcongr
      _ = (kp*(a₂+1+be))*(mag F:ℕ) := by ring
      _ ≤ (a₃*S+S)*(mag F:ℕ) := by gcongr
      _ = _ := by ring
  have c₃ : κ*S*q ≤ 64*kp := by
    calc κ*S*q ≤ kp*64 := by gcongr
      _ = _ := by ring
  linarith
theorem mul3_c (a b : B3) : |(mul3 a b).c*S-a.c*b.c| ≤ S := by
  have h₁ := shr_le (Nat.add (Nat.mul a.p b.p) (Nat.mul a.n b.n))
  have h₂ := shr_le (Nat.add (Nat.mul a.p b.n) (Nat.mul a.n b.p))
  simp only [mul3,B3.c]
  set P := shr (Nat.add (Nat.mul a.p b.p) (Nat.mul a.n b.n))
  set N := shr (Nat.add (Nat.mul a.p b.n) (Nat.mul a.n b.p))
  push_cast [Nat.add_eq,Nat.mul_eq] at h₁ h₂ ⊢
  exact abs_le.mpr ⟨by nlinarith only [h₁.1,h₁.2,h₂.1,h₂.2],by nlinarith only [h₁.1,h₁.2,h₂.1,h₂.2]⟩
theorem c_div {F : B3} {z : ℝ} (h : F.Holds z) : |z-F.c/S| *S ≤ F.r := by
  rw [show |z-F.c/S| *(S:ℝ) = |(z-F.c/S)*S| by rw [abs_mul,abs_of_pos S_pos],sub_mul,div_mul_cancel₀ _ S_pos.ne']
  exact h
theorem Ex_mono {a b : ℝ} (h : |a| ≤ b) : Ex a ≤ Ex b := by
  unfold Ex
  refine sum_le_sum fun r _ => ?_
  refine div_le_div_of_nonneg_right ((le_abs_self _).trans ?_) (Nat.cast_nonneg _)
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h _
theorem shr90 (x : ℕ) : ((Nat.shiftRight x 90:ℕ):ℝ)*2^90 ≤ x ∧ (x:ℝ) ≤ ((Nat.shiftRight x 90:ℕ)+1)*2^90 := by
  have h : Nat.shiftRight x 90 = x/2^90 := Nat.shiftRight_eq_div_pow _ _
  have h₁ := Nat.div_mul_le_self x (2^90)
  have h₂ := Nat.lt_div_mul_add (a:=x) (b:=2^90) (by positivity)
  rw [h]
  generalize x/2^90 = q at h₁ h₂ ⊢
  constructor
  · exact_mod_cast h₁
  · rw [add_mul,one_mul]; exact_mod_cast h₂.le
/-- bound of the source factor over a cell -/
theorem kap_num {x t : ℝ} {n : ℕ} (hx : |x| = n/125) (hn : n ≤ 1100) (ht : |t| ≤ 0.1375) :
    kap x t*S ≤ (Nat.add (Nat.shiftRight (hr KL n) 90) 4 : ℕ) := by
  have h₁ : Ex (x*t) ≤ Ex ((n:ℝ)/125*0.1375) := Ex_mono (by rw [abs_mul,hx]; gcongr)
  have h₂ : cc t ≤ 1 := by
    have : t^2 ≤ 0.1375^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    unfold cc; norm_num at this; nlinarith [sq_nonneg t]
  have h₃ : 0 ≤ Ex ((n:ℝ)/125*0.1375) := by unfold Ex; positivity
  have h₀ := (cc_rel ht).1
  have h₄ : kap x t ≤ Ex ((n:ℝ)/125*0.1375) := by
    unfold kap
    rcases le_total 0 (Ex (x*t)) with h|h
    · nlinarith
    · nlinarith
  refine (mul_le_mul_of_nonneg_right h₄ S_pos.le).trans ?_
  have h₅ : Ex ((n:ℝ)/125*0.1375)*2^130 ≤ (hr KL n:ℕ) := by
    have h0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
    simp only [hr,KL,Ex,sum_range_succ,range_zero,sum_empty,Nat.factorial,Nat.add_eq,Nat.mul_eq]
    push_cast
    have p1 : (0:ℝ) ≤ n^2 := by positivity
    have p2 : (0:ℝ) ≤ n^3 := by positivity
    have p3 : (0:ℝ) ≤ n^4 := by positivity
    have p4 : (0:ℝ) ≤ n^5 := by positivity
    have p5 : (0:ℝ) ≤ n^6 := by positivity
    ring_nf
    norm_num
    linarith
  have h₇ := (shr90 (hr KL n)).2
  rw [show (S:ℝ) = 2^40 by norm_num [S]]
  push_cast [Nat.add_eq]
  generalize Nat.shiftRight (hr KL n) 90 = K at h₇ ⊢
  have : Ex ((n:ℝ)/125*0.1375)*2^130 ≤ ((K:ℝ)+1)*2^90 := h₅.trans h₇
  nlinarith
end
end Wits.Gaussian.V14.Red.EP
