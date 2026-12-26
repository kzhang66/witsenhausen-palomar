/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EX
public import WitsBenchmark.ECst

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 100000
/-! Endpoint matrix, part 14: the Gaussian table. -/
open Finset
namespace Wits.Gaussian.V14.Red.EP
def gm : Nat := 1645504557321206042154969182557350504982735865633579863348609023
def gR : Nat := 1645504557321206042154969182557350504982735865633579863348609024
def gU : Nat := 1606938044258990275541962092341162602522202993782792835301376
def gstep (T Q n s : Nat) : Nat :=
  bnd (Nat.land s gm) fun R => bnd (phT T n) fun p => bnd (phT T (Nat.succ n)) fun p' => bnd (Nat.mul p R) fun a => bnd (Nat.mul p' gU) fun b =>
  Nat.add (Nat.div (Nat.mul R Q) gU) (Nat.mul gR (Nat.add (Nat.div s gR) (Nat.add (Nat.add (Nat.sub a (Nat.add b gU)) (Nat.sub b (Nat.add a gU))) (Nat.sub 18000000000000 p'))))
def gs (T Q s n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) s (fun i v => gstep T Q i v) n
theorem gstep_eq (T Q n s : ℕ) : gstep T Q n s = s%gR*Q/gU+gR*(s/gR+((phT T n*(s%gR)-(phT T (n+1)*gU+gU))+(phT T (n+1)*gU-(phT T n*(s%gR)+gU))+(18000000000000-phT T (n+1)))) := by
  have h : Nat.land s gm = s%gR := by
    have : Nat.land s gm = s &&& (2^210-1) := by norm_num [gm]; (try rfl)
    rw [this,Nat.and_two_pow_sub_one_eq_mod]; norm_num [gR]
  unfold gstep; simp only [bnd_eq]; rw [h]; rfl
theorem aux {a g x : ℕ} (h : a+g*x < g) : x = 0 := by
  by_contra hc
  have := Nat.mul_le_mul_left g (Nat.one_le_iff_ne_zero.mpr hc)
  omega
noncomputable section
def e1 : ℝ := Real.exp (-(1/31250))
theorem exp_box {x q e : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (h : |(∑ m ∈ range 14, (-x)^m/(m.factorial:ℝ))-q| ≤ e) (h' : x^14*(15/(Nat.factorial 14*14)) ≤ e) : |Real.exp (-x)-q| ≤ 2*e := by
  have := Real.exp_bound (x:=-x) (by rw [abs_neg,abs_of_nonneg hx]; exact hx1) (n:=14) (by norm_num)
  rw [abs_neg,abs_of_nonneg hx] at this
  have h₂ : x^14*(((Nat.succ 14:ℕ):ℝ)*(((Nat.factorial 14:ℕ):ℝ)*((14:ℕ):ℝ))⁻¹) = x^14*(15/(Nat.factorial 14*14)) := by push_cast; ring
  rw [← div_eq_mul_inv] at h₂
  rw [h₂] at this
  have := abs_sub_le (Real.exp (-x)) (∑ m ∈ range 14, (-x)^m/(m.factorial:ℝ)) q
  linarith
def q1 : ℕ := 1606886623064317490559649802648457550798543616494158603478130
def q2 : ℕ := 1606835203515096607735610518932484104439888357629671873050763
theorem e1_box : |e1*(gU:ℝ)-q1| ≤ 4 := by
  have h : |Real.exp (-(1/31250))-(q1:ℝ)/gU| ≤ 2*(2/gU) := by
    apply exp_box (by norm_num) (by norm_num)
    · simp only [sum_range_succ,range_zero,sum_empty,Nat.factorial]; rw [abs_le]; norm_num [q1,gU]
    · norm_num [gU,Nat.factorial]
  have hU : (0:ℝ) < gU := by norm_num [gU]
  have := mul_le_mul_of_nonneg_right h hU.le
  rwa [← abs_of_pos hU,← abs_mul,abs_of_pos hU,sub_mul,div_mul_cancel₀ _ hU.ne',show 2*(2/(gU:ℝ))*gU = 4 by field_simp; norm_num] at this
theorem e2_box : |e1^2*(gU:ℝ)-q2| ≤ 4 := by
  have h : |Real.exp (-(2/31250))-(q2:ℝ)/gU| ≤ 2*(2/gU) := by
    apply exp_box (by norm_num) (by norm_num)
    · simp only [sum_range_succ,range_zero,sum_empty,Nat.factorial]; rw [abs_le]; norm_num [q2,gU]
    · norm_num [gU,Nat.factorial]
  have hU : (0:ℝ) < gU := by norm_num [gU]
  have := mul_le_mul_of_nonneg_right h hU.le
  have e : e1^2 = Real.exp (-(2/31250)) := by unfold e1; rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  rwa [← abs_of_pos hU,← abs_mul,abs_of_pos hU,sub_mul,div_mul_cancel₀ _ hU.ne',show 2*(2/(gU:ℝ))*gU = 4 by field_simp; norm_num] at this
theorem gg_step (n : ℕ) : gg (((n+1:ℕ):ℝ)/125) = gg ((n:ℝ)/125)*e1^(2*n+1) := by
  unfold gg e1; rw [← Real.exp_nat_mul,← Real.exp_add]; congr 1; push_cast; ring
theorem table_ok {T N : ℕ} (h₀ : phT T 0 = 2^100) (hN : N ≤ 1100) (h : gs T q2 q1 N < gR) : ∀ n ≤ N, PHok (phT T n) n := by
  have hs (n) : gs T q2 q1 (n+1) = gstep T q2 n (gs T q2 q1 n) := rfl
  have hR : 0 < gR := by norm_num [gR]
  have hU : (0:ℝ) < gU := by norm_num [gU]
  have hU' : 0 < gU := by norm_num [gU]
  have hz : ∀ k ≤ N, gs T q2 q1 (N-k) < gR := by
    intro k
    induction k with
    | zero => intro _; exact h
    | succ k ih =>
      intro hk
      have := ih (by omega)
      rw [show N-k = (N-(k+1))+1 by omega,hs,gstep_eq] at this
      have h₂ : gs T q2 q1 (N-(k+1))/gR = 0 := (Nat.add_eq_zero.mp (aux this)).1
      rcases Nat.div_eq_zero_iff.mp h₂ with h₃|h₃
      · omega
      · exact h₃
  have hz' (n) (hn : n ≤ N) : gs T q2 q1 n < gR := by have := hz (N-n) (by omega); rwa [show N-(N-n) = n by omega] at this
  have hb (n) (hn : n < N) : gs T q2 q1 (n+1) = gs T q2 q1 n*q2/gU ∧ phT T n*gs T q2 q1 n ≤ phT T (n+1)*gU+gU ∧ phT T (n+1)*gU ≤ phT T n*gs T q2 q1 n+gU ∧ 18000000000000 ≤ phT T (n+1) := by
    have h₁ := hz' n hn.le
    have h₂ := hz' (n+1) hn
    rw [hs,gstep_eq,Nat.mod_eq_of_lt h₁,Nat.div_eq_of_lt h₁] at h₂ ⊢
    have h₃ := aux h₂
    rw [h₃]
    refine ⟨by ring,?_,?_,?_⟩ <;> omega
  have he0 : 0 < e1 := Real.exp_pos _
  have he1 : e1 ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hq2 : (q2:ℝ) ≤ gU := by norm_num [q2,gU]
  -- the odd powers
  have hp : ∀ n ≤ N, |e1^(2*n+1)*(gU:ℝ)-gs T q2 q1 n| ≤ 6*(n+1) := by
    intro n
    induction n with
    | zero => intro _; have : gs T q2 q1 0 = q1 := rfl
              rw [this]; simpa using e1_box.trans (by norm_num)
    | succ n ih =>
      intro hn
      have h₁ := ih (by omega)
      rw [(hb n (by omega)).1]
      have h₂ := div_le' (gs T q2 q1 n*q2) gU hU'
      change (((gs T q2 q1 n*q2/gU:ℕ):ℝ))*gU ≤ _ ∧ _ ≤ (((gs T q2 q1 n*q2/gU:ℕ):ℝ))*gU+gU at h₂
      push_cast at h₂ ⊢
      set R : ℝ := (gs T q2 q1 n:ℝ)
      set R' : ℝ := ((gs T q2 q1 n*q2/gU:ℕ):ℝ)
      have h₃ : |e1^(2*n+1)*(gU:ℝ)*(e1^2*gU)-R*q2| ≤ 6*(n+1)*gU+4*gU := by
        rw [show e1^(2*n+1)*(gU:ℝ)*(e1^2*gU)-R*q2 = (e1^(2*n+1)*(gU:ℝ)-R)*q2+e1^(2*n+1)*gU*(e1^2*gU-q2) by ring]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg q2 : (0:ℝ) ≤ q2)]; exact mul_le_mul h₁ hq2 (Nat.cast_nonneg _) (by positivity)
        · rw [abs_mul,abs_of_pos (by positivity : 0 < e1^(2*n+1)*(gU:ℝ)),mul_comm (4:ℝ)]
          exact mul_le_mul (mul_le_of_le_one_left hU.le (pow_le_one₀ he0.le he1)) e2_box (abs_nonneg _) hU.le
      rw [show e1^(2*(n+1)+1)*(gU:ℝ)-R' = (e1^(2*n+1)*(gU:ℝ)*(e1^2*gU)-R'*gU)/gU by field_simp; (try ring),abs_div,abs_of_pos hU,div_le_iff₀ hU]
      rw [abs_le] at h₃ ⊢
      constructor <;> linarith [h₃.1,h₃.2,h₂.1,h₂.2]
  intro n hn
  have key : 18000000000000 ≤ phT T n ∧ |gg ((n:ℝ)/125)*2^100-(phT T n:ℝ)| ≤ (n:ℝ)*(6/10^14)*(phT T n:ℝ) := by
    induction n with
    | zero => rw [h₀]; constructor
              · norm_num
              · norm_num [gg]
    | succ n ih =>
      obtain ⟨h₁,h₂⟩ := ih (by omega)
      obtain ⟨-,h₃,h₄,h₅⟩ := hb n (by omega)
      refine ⟨h₅,?_⟩
      have h₆ := hp n (by omega)
      rw [gg_step]
      have h₃' : (phT T n:ℝ)*gs T q2 q1 n ≤ phT T (n+1)*gU+gU := by exact_mod_cast h₃
      have h₄' : (phT T (n+1):ℝ)*gU ≤ phT T n*gs T q2 q1 n+gU := by exact_mod_cast h₄
      have h₅' : (18000000000000:ℝ) ≤ phT T (n+1) := by exact_mod_cast h₅
      have hp2 : (phT T n:ℝ) ≤ 2^101 := by exact_mod_cast (phT_lt T n).le
      set p : ℝ := (phT T n:ℝ)
      set p' : ℝ := (phT T (n+1):ℝ)
      set R : ℝ := (gs T q2 q1 n:ℝ)
      set ρ := e1^(2*n+1)
      have hρ : 0 < ρ := by positivity
      have hp0 : 0 ≤ p := Nat.cast_nonneg _
      have hn' : (n:ℝ) ≤ 1100 := by exact_mod_cast (by omega : n ≤ 1100)
      have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
      -- p*ρ against p'
      have k₁ : |p*ρ-p'| ≤ 1.001 := by
        rw [show p*ρ-p' = (p*(ρ*gU-R)+(p*R-p'*gU))/gU by field_simp; (try ring),abs_div,abs_of_pos hU,div_le_iff₀ hU]
        refine (abs_add_le _ _).trans ?_
        have a₁ : |p*(ρ*gU-R)| ≤ 2^101*(6*(1100+1)) := by
          rw [abs_mul,abs_of_nonneg hp0]; exact mul_le_mul hp2 (h₆.trans (by linarith)) (abs_nonneg _) (by norm_num)
        have a₂ : |p*R-p'*gU| ≤ gU := by rw [abs_le]; constructor <;> linarith
        have a₃ : (2:ℝ)^101*(6*(1100+1)) ≤ 0.001*gU := by norm_num [gU]
        linarith
      rw [show gg ((n:ℝ)/125)*ρ*2^100-p' = (gg ((n:ℝ)/125)*2^100-p)*ρ+(p*ρ-p') by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_pos hρ]
      have k₂ : |gg ((n:ℝ)/125)*2^100-p| *ρ ≤ (n:ℝ)*(6/10^14)*(p*ρ) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₂ hρ.le
      have k₃ : p*ρ ≤ p'+1.001 := by linarith [(abs_le.mp k₁).2]
      have k₄ : (n:ℝ)*(6/10^14)*(p*ρ) ≤ (n:ℝ)*(6/10^14)*(p'+1.001) := mul_le_mul_of_nonneg_left k₃ (by positivity)
      push_cast
      nlinarith
  refine ⟨by omega,key.2.trans ?_⟩
  have hn' : (n:ℝ) ≤ 1100 := by exact_mod_cast (by omega : n ≤ 1100)
  have : (0:ℝ) ≤ phT T n := Nat.cast_nonneg _
  rw [le_div_iff₀ (by norm_num)]
  nlinarith
end
theorem PT_zero : phT PT 0 = 2^100 := by decide +kernel
theorem PT_run : Nat.ble (Nat.succ (gs PT q2 q1 1100)) gR = true := by decide +kernel
theorem PT_ok : ∀ n ≤ 1100, PHok (phT PT n) n := table_ok PT_zero le_rfl (Nat.le_of_ble_eq_true PT_run)
end Wits.Gaussian.V14.Red.EP
