/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.B4_M

@[expose] public section

/-! Lane B, part 5: the error of one cell in closed form, and its size against the mass. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PanPlan
open Finset Real
open Wits.Gaussian (unitFactor)
open Wits.Gaussian.V13.Flow (gauss)

/-! ### The closed form -/
def c9 : ℝ := 65536/2^61
def c1 : ℝ := 4.3445e-19
def T1 (D : ℝ) : ℝ := c1*((D+12.69)*(0.21875*(D+2.2858)))*exp (D/4)*exp (-(D^2/2))
def T9 (D : ℝ) : ℝ := c9*(D+12)*((D/4)^9/362880)*exp (D/16)*exp (-(D^2/2))
def T8 (D : ℝ) : ℝ := c9/4*((D/4)^8/40320)*exp (D/12)*exp (-(D^2/2))
def Tt (τ S D : ℝ) : ℝ := 8.001*τ*(D+12.3)*((D/4)^20/2432902008176640000)*exp (S*D)*exp (-(D^2/2))
def Tb (Λ D : ℝ) : ℝ := 8.002*Λ*3e-28*(D+12.25)
def To (S D : ℝ) : ℝ := 8.001*(D+12.3)*exp (S*D)*exp (-(D^2/2))

theorem exp_low {y : ℝ} (_ : 0 ≤ y) : 1+y ≤ exp y := by linarith [Real.add_one_le_exp y]
theorem exp_quad {y : ℝ} (hy : 0 ≤ y) : 1+y+y^2/2 ≤ exp y := Real.quadratic_le_exp_of_nonneg hy
/-- the part with the orders up to 8 -/
theorem Pm_low {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (n : ℕ) : ∑ k ∈ Finset.range (n+1), x^k/(k.factorial:ℝ)*(7*k+a) ≤ (7*x+a)*exp x := by
  have h₁ := Real.sum_le_exp_of_nonneg hx n
  have h₂ := Real.sum_le_exp_of_nonneg hx (n+1)
  have e : ∑ k ∈ Finset.range (n+1), x^k/(k.factorial:ℝ)*(7*k+a) = 7*x*∑ k ∈ Finset.range n, x^k/(k.factorial:ℝ)+a*∑ k ∈ Finset.range (n+1), x^k/(k.factorial:ℝ) := by
    have e₁ : ∑ k ∈ Finset.range (n+1), x^k/(k.factorial:ℝ)*(7*k) = 7*x*∑ k ∈ Finset.range n, x^k/(k.factorial:ℝ) := by
      rw [sum_range_succ',mul_sum]
      simp only [Nat.cast_zero,mul_zero,add_zero]
      refine sum_congr rfl fun k _ => ?_
      have hk : ((k+1).factorial:ℝ) = (k+1)*(k.factorial:ℝ) := by rw [Nat.factorial_succ]; push_cast; ring
      have h₀ : (k.factorial:ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      have h₃ : ((k:ℝ)+1) ≠ 0 := by positivity
      rw [hk]; push_cast; field_simp; (try ring)
    rw [←e₁,mul_sum,←sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
  rw [e]
  have := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 7*x by positivity)
  have := mul_le_mul_of_nonneg_left h₂ ha
  linarith
theorem Pm_zero {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 3) : Pm x 0 ≤ 1/2^80*((7*x+4)*exp x)+1/2^61*(x^9/362880*exp (x/4)) := by
  have h₁ := Pm_low (a:=4) hx (by norm_num) 8
  have h₂ : x^9/362880*(1+x/4+x^2/32) ≤ x^9/362880*exp (x/4) := mul_le_mul_of_nonneg_left ((by ring : 1+x/4+x^2/32 = 1+x/4+(x/4)^2/2).le.trans (exp_quad (by positivity))) (by positivity)
  have h₃ : ∑ n ∈ Finset.range 11, x^(n+9)/((n+9).factorial:ℝ)*(n+1) ≤ x^9/362880*(1+x/4+x^2/32) := by
    have e : ∑ n ∈ Finset.range 11, x^(n+9)/((n+9).factorial:ℝ)*(n+1) = x^9/362880*(1+2*x/10+3*x^2/110+4*x^3/1320+5*x^4/17160+6*x^5/240240+7*x^6/3603600+8*x^7/57657600+
        9*x^8/980179200+10*x^9/17643225600+11*x^10/335221286400) := by
      simp only [sum_range_succ,sum_range_zero,Nat.factorial]; push_cast; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have p : ∀ k : ℕ, x^(k+1) ≤ x*3^k := fun k => by rw [pow_succ,mul_comm]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h k) hx
    have p₁ := p 1; have p₂ := p 2; have p₃ := p 3; have p₄ := p 4; have p₅ := p 5; have p₆ := p 6; have p₇ := p 7; have p₈ := p 8; have p₉ := p 9
    have p₀ := sq_nonneg x
    norm_num at p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉
    linarith
  have e : Pm x 0 = 1/2^80*∑ n ∈ Finset.range 9, x^n/n.factorial*(7*n+4)+1/2^61*∑ n ∈ Finset.range 11, x^(n+9)/((n+9).factorial:ℝ)*(n+1) := by
    rw [Pm,show 20 = 9+11 from rfl,sum_range_add,mul_sum,mul_sum]
    refine congrArg₂ _ (sum_congr rfl fun n hn => ?_) (sum_congr rfl fun n _ => ?_)
    · rw [momErr,if_pos (by have := Finset.mem_range.mp hn; omega)]; push_cast; ring
    · rw [momErr,if_neg (by omega),add_comm 9 n]; push_cast; ring
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) (mul_le_mul_of_nonneg_left (h₃.trans h₂) (by positivity))
theorem Pm_one {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 3) : Pm x 1 ≤ 1/2^80*((7*x+11)*exp x)+1/2^61*(x^8/40320*exp (x/3)) := by
  have h₁ := Pm_low (a:=11) hx (by norm_num) 7
  have h₂ : x^8/40320*(1+x/3+x^2/18) ≤ x^8/40320*exp (x/3) := mul_le_mul_of_nonneg_left ((by ring : 1+x/3+x^2/18 = 1+x/3+(x/3)^2/2).le.trans (exp_quad (by positivity))) (by positivity)
  have h₃ : ∑ n ∈ Finset.range 12, x^(n+8)/((n+8).factorial:ℝ)*(n+1) ≤ x^8/40320*(1+x/3+x^2/18) := by
    have e : ∑ n ∈ Finset.range 12, x^(n+8)/((n+8).factorial:ℝ)*(n+1) = x^8/40320*(1+2*x/9+3*x^2/90+4*x^3/990+5*x^4/11880+6*x^5/154440+7*x^6/2162160+8*x^7/32432400+
        9*x^8/518918400+10*x^9/8821612800+11*x^10/158789030400+12*x^11/3016991577600) := by
      simp only [sum_range_succ,sum_range_zero,Nat.factorial]; push_cast; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have p : ∀ k : ℕ, x^(k+1) ≤ x*3^k := fun k => by rw [pow_succ,mul_comm]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h k) hx
    have p₁ := p 1; have p₂ := p 2; have p₃ := p 3; have p₄ := p 4; have p₅ := p 5; have p₆ := p 6; have p₇ := p 7; have p₈ := p 8; have p₉ := p 9; have p₁₀ := p 10
    have p₀ := sq_nonneg x
    norm_num at p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀
    linarith
  have e : Pm x 1 = 1/2^80*∑ n ∈ Finset.range 8, x^n/n.factorial*(7*n+11)+1/2^61*∑ n ∈ Finset.range 12, x^(n+8)/((n+8).factorial:ℝ)*(n+1) := by
    rw [Pm,show 20 = 8+12 from rfl,sum_range_add,mul_sum,mul_sum]
    refine congrArg₂ _ (sum_congr rfl fun n hn => ?_) (sum_congr rfl fun n _ => ?_)
    · rw [momErr,if_pos (by have := Finset.mem_range.mp hn; omega)]; push_cast; ring
    · rw [momErr,if_neg (by omega),add_comm 8 n]; push_cast; ring
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) (mul_le_mul_of_nonneg_left (h₃.trans h₂) (by positivity))

/-- both sums of a kept cell together -/
theorem kept_bd {ι : Type*} [Fintype ι] {m o : ι → ℝ} {S K L x Λ τ : ℝ} (hK : 0 ≤ K) (hm : ∀ j, 0 ≤ m j) (hS : 0 ≤ S) (hS' : S ≤ 0.2701) (ho : ∀ j, |o j| ≤ S) (hx : L = 4*x)
    (hx' : |L| ≤ 12) {d a : ℕ → ℝ} {s : ℝ} (hs : s = 1 ∨ s = -1) (hxs : x = s*|x|)
    (hd : ∑ n ∈ Finset.range 20, |d n-exp (-(L^2/2))*|x|^n/n.factorial| ≤ 1e-23*exp (-(L^2/2)+|x|)+3e-28) (ha : ∀ n ≤ 20, |mom K m o n-a n| ≤ momErr n)
    (hΛ : ∀ n ≤ 20, (4*S)^n ≤ Λ) (h₀ : mom K m o 0 ≤ 8.001/2^16) (h₂₀ : mom K m o 20 ≤ τ*mom K m o 0) (hΛ' : Λ ≤ 4.7) (hτ : 0 ≤ τ) :
    2^16*((|L|+12)*|∑ n ∈ Finset.range 20, s^n*d n*a (n+0)-wex K m o L 0|+|∑ n ∈ Finset.range 20, s^n*d n*a (n+1)-wex K m o L 1|/4) ≤
      T1 |L|+T9 |L|+T8 |L|+Tt τ S |L|+Tb Λ |L| := by
  have e₀ := cell_error (q:=0) hK hm ho hx hs hxs hd ha hΛ (by norm_num)
  have e₁ := cell_error (q:=1) hK hm ho hx hs hxs hd ha hΛ le_rfl
  have hD : |x| = |L|/4 := by rw [hx,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]; ring
  set D := |L| with hDd
  have hD₀ : 0 ≤ D := abs_nonneg _
  have hL : L^2 = D^2 := (sq_abs L).symm
  have p₀ := Pm_zero (abs_nonneg x) (by rw [hD]; linarith)
  have p₁ := Pm_one (abs_nonneg x) (by rw [hD]; linarith)
  have hΛ₁ : 1 ≤ Λ := by simpa using hΛ 0 (by norm_num)
  rw [hD,hL] at e₀ e₁
  rw [hD] at p₀ p₁
  set g := exp (-(D^2/2)) with hg
  have hg₀ : 0 < g := exp_pos _
  set a₀ := mom K m o 0
  have ha₀ : 0 ≤ a₀ := mom_even hK hm (by decide)
  set b := mom K m o 20
  have eθ : exp (-(D^2/2)+D/4) = g*exp (D/4) := by rw [exp_add]
  rw [eθ] at e₀ e₁
  set θ := 1e-23*(g*exp (D/4))+3e-28 with hθ
  have hθ₀ : 0 ≤ θ := by positivity
  set R := (D/4)^20/(Nat.factorial 20:ℝ)*exp (4*S*(D/4)) with hR
  have hR₀ : 0 ≤ R := by positivity
  have hb : 0 ≤ b := mom_even hK hm (by decide)
  have k₁ : (D+12)*(g*Pm (D/4) 0+θ*(Λ*a₀+1/2^57)+g*R*(4*S)^0*b)+(g*Pm (D/4) 1+θ*(Λ*a₀+1/2^57)+g*R*(4*S)^1*b)/4 ≤
      g*((D+12)*Pm (D/4) 0+Pm (D/4) 1/4)+θ*(Λ*a₀+1/2^57)*(D+12.25)+g*R*b*(D+12.3) := by
    have : g*R*b*S ≤ g*R*b*0.2701 := mul_le_mul_of_nonneg_left hS' (by positivity)
    have : 0 ≤ g*R*b := by positivity
    rw [pow_zero,pow_one]; linarith
  have k₂ := add_le_add (mul_le_mul_of_nonneg_left e₀ (by positivity : 0 ≤ D+12)) (div_le_div_of_nonneg_right e₁ (by norm_num : (0:ℝ) ≤ 4))
  have k₃ : 2^16*(Λ*a₀+1/2^57) ≤ 8.002*Λ := by
    have : Λ*a₀ ≤ Λ*(8.001/2^16) := mul_le_mul_of_nonneg_left h₀ (by linarith)
    have : 2^16*(Λ*(8.001/2^16)+1/2^57) = 8.001*Λ+2^16/2^57 := by ring
    have : (2:ℝ)^16/2^57 ≤ 0.001 := by norm_num
    linarith
  have k₄ : 2^16*b ≤ 8.001*τ := by
    have : τ*a₀ ≤ τ*(8.001/2^16) := mul_le_mul_of_nonneg_left h₀ hτ
    have : 2^16*(τ*(8.001/2^16)) = 8.001*τ := by ring
    linarith
  have k₅ : θ*(2^16*(Λ*a₀+1/2^57))*(D+12.25) ≤ θ*(8.002*Λ)*(D+12.25) := by gcongr
  have k₆ : g*R*(2^16*b)*(D+12.3) ≤ g*R*(8.001*τ)*(D+12.3) := by gcongr
  have k₇ : g*((D+12)*Pm (D/4) 0+Pm (D/4) 1/4) ≤ g*((D+12)*(1/2^80*((7*(D/4)+4)*exp (D/4))+1/2^61*((D/4)^9/362880*exp (D/4/4)))+
      (1/2^80*((7*(D/4)+11)*exp (D/4))+1/2^61*((D/4)^8/40320*exp (D/4/3)))/4) := by gcongr
  have eR : R = (D/4)^20/2432902008176640000*exp (S*D) := by
    have e₂₀ : ((Nat.factorial 20:ℕ):ℝ) = 2432902008176640000 := by norm_num [Nat.factorial]
    rw [hR,e₂₀,show 4*S*(D/4) = S*D by ring]
  have k₈ : 2^16*(g*((D+12)*(1/2^80*((7*(D/4)+4)*exp (D/4)))+(1/2^80*((7*(D/4)+11)*exp (D/4)))/4))+8.002*Λ*1e-23*(g*exp (D/4)*(D+12.25)) ≤ T1 D := by
    have q : 0 ≤ g*exp (D/4) := by positivity
    have a₁ : 2^16*(1/2^80*((D+12)*(7*(D/4)+4)+(7*(D/4)+11)/4))+8.002*Λ*1e-23*(D+12.25) ≤ c1*((D+12.69)*(0.21875*(D+2.2858))) := by
      have b₁ : 8.002*Λ*1e-23*(D+12.25) ≤ 8.002*4.7*1e-23*(D+12.25) := by gcongr
      have b₂ : 0 ≤ D*D := mul_nonneg hD₀ hD₀
      unfold c1; norm_num at b₁ ⊢; nlinarith
    calc _ = (2^16*(1/2^80*((D+12)*(7*(D/4)+4)+(7*(D/4)+11)/4))+8.002*Λ*1e-23*(D+12.25))*(g*exp (D/4)) := by ring
      _ ≤ c1*((D+12.69)*(0.21875*(D+2.2858)))*(g*exp (D/4)) := mul_le_mul_of_nonneg_right a₁ q
      _ = T1 D := by unfold T1; ring
  refine (mul_le_mul_of_nonneg_left (k₂.trans k₁) (by positivity)).trans ?_
  have e₂ : D/4/4 = D/16 := by ring
  have e₃ : D/4/3 = D/12 := by ring
  rw [e₂,e₃] at k₇
  have f₂ : T9 D+T8 D = 2^16*(g*((D+12)*(1/2^61*((D/4)^9/362880*exp (D/16)))+(1/2^61*((D/4)^8/40320*exp (D/12)))/4)) := by unfold T9 T8 c9; ring
  have f₃ : Tt τ S D = g*R*(8.001*τ)*(D+12.3) := by rw [eR]; unfold Tt; ring
  have f₄ : θ*(8.002*Λ)*(D+12.25) = 8.002*Λ*1e-23*(g*exp (D/4)*(D+12.25))+Tb Λ D := by rw [hθ]; unfold Tb; ring
  linarith

/-! ### Majorants -/
theorem lin_exp {a h D : ℝ} (ha : 0 < a+h) : D+h ≤ (a+h)*exp ((D-a)/(a+h)) := by
  have := Real.add_one_le_exp ((D-a)/(a+h))
  have e : (a+h)*((D-a)/(a+h)+1) = D+h := by field_simp; (try ring)
  rw [←e]; exact mul_le_mul_of_nonneg_left this ha.le
theorem pow_exp {a D : ℝ} (ha : 0 < a) (hD : 0 ≤ D) (n : ℕ) : (D/4)^n ≤ (a/4)^n*exp (n*(D/a-1)) := by
  have h := Real.add_one_le_exp (D/a-1)
  rw [sub_add_cancel] at h
  have h₁ := pow_le_pow_left₀ (by positivity) h n
  rw [←exp_nat_mul] at h₁
  have e : (D/4)^n = (a/4)^n*(D/a)^n := by rw [←mul_pow]; congr 1; field_simp; (try ring)
  rw [e]; exact mul_le_mul_of_nonneg_left h₁ (by positivity)

def X1 (a D : ℝ) : ℝ := (D-a)/(a+12.69)+(D-a)/(a+2.2858)+D/4-D^2/2
def X9 (a D : ℝ) : ℝ := (D-a)/(a+12)+9*(D/a-1)+D/16-D^2/2
def X8 (a D : ℝ) : ℝ := 8*(D/a-1)+D/12-D^2/2
def Xt (a S D : ℝ) : ℝ := (D-a)/(a+12.3)+20*(D/a-1)+S*D-D^2/2
def Xo (S D : ℝ) : ℝ := (D-12)/24.3+S*D-D^2/2
theorem T1_le {a D : ℝ} (ha : 0 < a) (hD : 0 ≤ D) : T1 D ≤ c1*((a+12.69)*(0.21875*(a+2.2858)))*exp (X1 a D) := by
  have e : exp (X1 a D) = exp ((D-a)/(a+12.69))*exp ((D-a)/(a+2.2858))*exp (D/4)*exp (-(D^2/2)) := by rw [←exp_add,←exp_add,←exp_add]; congr 1
  have h := lin_exp (a:=a) (h:=12.69) (D:=D) (by linarith)
  have h' := lin_exp (a:=a) (h:=2.2858) (D:=D) (by linarith)
  have hc : 0 ≤ c1 := by unfold c1; norm_num
  rw [T1,e]
  calc c1*((D+12.69)*(0.21875*(D+2.2858)))*exp (D/4)*exp (-(D^2/2)) = (D+12.69)*(D+2.2858)*(c1*0.21875*exp (D/4)*exp (-(D^2/2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h h' (by linarith) (by positivity)) (by positivity)
    _ = _ := by ring
theorem T9_le {a D : ℝ} (ha : 0 < a) (hD : 0 ≤ D) : T9 D ≤ c9*(a+12)*((a/4)^9/362880)*exp (X9 a D) := by
  have e : exp (X9 a D) = exp ((D-a)/(a+12))*exp ((9:ℕ)*(D/a-1))*exp (D/16)*exp (-(D^2/2)) := by rw [←exp_add,←exp_add,←exp_add]; congr 1
  have h := lin_exp (a:=a) (h:=12) (D:=D) (by linarith)
  have h' := pow_exp ha hD 9
  have hc : 0 ≤ c9 := by unfold c9; positivity
  rw [T9,e]
  calc c9*(D+12)*((D/4)^9/362880)*exp (D/16)*exp (-(D^2/2)) = (D+12)*(D/4)^9*(c9/362880*exp (D/16)*exp (-(D^2/2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h h' (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring
theorem T8_le {a D : ℝ} (ha : 0 < a) (hD : 0 ≤ D) : T8 D ≤ c9/4*((a/4)^8/40320)*exp (X8 a D) := by
  have e : exp (X8 a D) = exp ((8:ℕ)*(D/a-1))*exp (D/12)*exp (-(D^2/2)) := by rw [←exp_add,←exp_add]; congr 1
  have h' := pow_exp ha hD 8
  have hc : 0 ≤ c9 := by unfold c9; positivity
  rw [T8,e]
  calc c9/4*((D/4)^8/40320)*exp (D/12)*exp (-(D^2/2)) = (D/4)^8*(c9/4/40320*exp (D/12)*exp (-(D^2/2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h' (by positivity)
    _ = _ := by ring
theorem Tt_le {a D τ S : ℝ} (ha : 0 < a) (hD : 0 ≤ D) (hτ : 0 ≤ τ) : Tt τ S D ≤ 8.001*τ*(a+12.3)*((a/4)^20/2432902008176640000)*exp (Xt a S D) := by
  have e : exp (Xt a S D) = exp ((D-a)/(a+12.3))*exp ((20:ℕ)*(D/a-1))*exp (S*D)*exp (-(D^2/2)) := by rw [←exp_add,←exp_add,←exp_add]; congr 1
  have h := lin_exp (a:=a) (h:=12.3) (D:=D) (by linarith)
  have h' := pow_exp ha hD 20
  rw [Tt,e]
  calc 8.001*τ*(D+12.3)*((D/4)^20/2432902008176640000)*exp (S*D)*exp (-(D^2/2)) = (D+12.3)*(D/4)^20*(8.001*τ/2432902008176640000*exp (S*D)*exp (-(D^2/2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h h' (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring
theorem To_le {D S : ℝ} : To S D ≤ 8.001*24.3*exp (Xo S D) := by
  have e : exp (Xo S D) = exp ((D-12)/(12+12.3))*exp (S*D)*exp (-(D^2/2)) := by rw [←exp_add,←exp_add]; congr 1; unfold Xo; ring
  have h := lin_exp (a:=12) (h:=12.3) (D:=D) (by norm_num)
  rw [To,e]
  calc 8.001*(D+12.3)*exp (S*D)*exp (-(D^2/2)) = (D+12.3)*(8.001*exp (S*D)*exp (-(D^2/2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

/-! ### Against the mass -/
theorem exp_32 (n : ℕ) : exp ((n:ℝ)/32) ≤ 1.0317435^n := by
  have h : exp (1/32) ≤ 1.0317435 := by
    refine (pow_le_pow_iff_left₀ (exp_pos _).le (by norm_num) (by norm_num : (32:ℕ) ≠ 0)).mp ?_
    rw [←exp_nat_mul]
    refine le_trans (le_of_eq (by norm_num)) (Real.exp_one_lt_d9.le.trans (by norm_num))
  rw [show (n:ℝ)/32 = n*(1/32) by ring,exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le h n
theorem exp_neg_m (m : ℕ) : exp (-(m:ℝ)) ≤ 0.36788^m := by
  have h : exp (-1) ≤ 0.36788 := by
    rw [exp_neg]; exact (inv_anti₀ (by norm_num) Real.exp_one_gt_d9.le).trans (by norm_num)
  rw [show -(m:ℝ) = m*(-1) by ring,exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le h m
theorem fin {w β M T C E W F c : ℝ} (n m : ℕ) (hw₀ : 0 ≤ w) (hC : 0 ≤ C) (hβ : 0 ≤ β) (hT : T ≤ C*exp E) (hw : w ≤ 0.39895*exp W) (hM : 0.187*(β*exp (-F)) ≤ M)
    (h : W+E+F ≤ n/32-m) (hc : 2.13343*C*(1.0317435^n*0.36788^m) ≤ c) : w*(β*T) ≤ c*M := by
  have hM₀ : 0 ≤ M := le_trans (by positivity) hM
  have e : exp W*exp E ≤ (1.0317435^n*0.36788^m)*exp (-F) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul (exp_32 n) (exp_neg_m m) (exp_pos _).le (by positivity)) (exp_pos _).le)
    rw [←exp_add,←exp_add,←exp_add]; exact exp_le_exp.mpr (by linarith)
  calc w*(β*T) ≤ w*(β*(C*exp E)) := by gcongr
    _ ≤ 0.39895*exp W*(β*(C*exp E)) := mul_le_mul_of_nonneg_right hw (by positivity)
    _ = 0.39895*C*β*(exp W*exp E) := by ring
    _ ≤ 0.39895*C*β*((1.0317435^n*0.36788^m)*exp (-F)) := mul_le_mul_of_nonneg_left e (by positivity)
    _ = 0.39895/0.187*C*(1.0317435^n*0.36788^m)*(0.187*(β*exp (-F))) := by ring
    _ ≤ 0.39895/0.187*C*(1.0317435^n*0.36788^m)*M := mul_le_mul_of_nonneg_left hM (by positivity)
    _ ≤ 2.13343*C*(1.0317435^n*0.36788^m)*M := by gcongr; norm_num
    _ ≤ c*M := mul_le_mul_of_nonneg_right hc hM₀
/-- the weight of a signal at distance `d` -/
theorem weight_le {t : ℝ} : gauss t*exp |t| ≤ 0.39895*exp (0.5-(|t|-1)^2/2) := by
  have e : gauss t*exp |t| = unitFactor*exp (0.5-(|t|-1)^2/2) := by
    rw [gauss,mul_assoc,←exp_add]; congr 2; rw [←sq_abs t]; ring
  rw [e]; exact mul_le_mul_of_nonneg_right uf_le (exp_pos _).le
theorem num_c1 : 0 ≤ c1 := by unfold c1; norm_num
theorem num_c9 : 0 ≤ c9 := by unfold c9; positivity
end PanPlan
end
