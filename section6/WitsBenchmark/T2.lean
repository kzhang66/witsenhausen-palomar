/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.T1

@[expose] public section

/-! Lane B: the Gaussian table, digits of the recurrence and their errors. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan
open Finset
open Pan (pf Gd)

def conv {R : Type*} [CommSemiring R] (u v : ℕ → R) (k : ℕ) : R := ∑ i ∈ Finset.range (k+1), u i*v (k-i)

section
open Polynomial
theorem MP_eq : Pan.MP = pf 256 24 (fun _ => 2^256-2^104) := by decide +kernel
theorem pf_mul_low {w n : ℕ} (hn : 0 < n) (u v : ℕ → ℕ) : ∃ r, pf w n u*pf w n v = pf w n (conv u v)+2^(w*n)*r := by
  set p : ℕ[X] := ∑ i ∈ Finset.range n, C (u i)*X^i with hp
  set q : ℕ[X] := ∑ i ∈ Finset.range n, C (v i)*X^i with hq
  have cf : ∀ (f : ℕ → ℕ) k, (∑ i ∈ Finset.range n, C (f i)*X^i : ℕ[X]).coeff k = if k < n then f k else 0 := fun f k => by
    simp [finsetSum_coeff,coeff_C_mul,coeff_X_pow]
  have ev : ∀ f : ℕ → ℕ, pf w n f = (∑ i ∈ Finset.range n, C (f i)*X^i : ℕ[X]).eval (2^w) := fun f => by
    rw [Pan.pf_sum,eval_finsetSum]
    exact sum_congr rfl fun k _ => by rw [eval_mul,eval_C,eval_pow,eval_X,pow_mul]
  have hd : (p*q).natDegree < n+n := by
    have h : ∀ f : ℕ → ℕ, (∑ i ∈ Finset.range n, C (f i)*X^i : ℕ[X]).natDegree ≤ n-1 := fun f =>
      natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by rw [cf,if_neg (by omega)]
    have := natDegree_mul_le (p:=p) (q:=q)
    have h₁ := h u; have h₂ := h v
    rw [←hp] at h₁; rw [←hq] at h₂
    omega
  refine ⟨∑ k ∈ Finset.range n, (p*q).coeff (n+k)*2^(w*k),?_⟩
  rw [ev u,ev v,←hp,←hq,←eval_mul,eval_eq_sum_range' hd,sum_range_add,Pan.pf_sum]
  have h₂ : ∑ k ∈ Finset.range n, (p*q).coeff (n+k)*(2^w)^(n+k) = ∑ k ∈ Finset.range n, 2^(w*n)*((p*q).coeff (n+k)*2^(w*k)) :=
    sum_congr rfl fun k _ => by rw [←pow_mul,mul_add,pow_add]; ring
  have h₁ : ∑ k ∈ Finset.range n, (p*q).coeff k*(2^w)^k = ∑ k ∈ Finset.range n, conv u v k*2^(w*k) := by
    refine sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.mp hk
    rw [←pow_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,conv]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    (try dsimp only)
    rw [hp,hq,cf,cf,if_pos (by omega),if_pos (by omega)]
  rw [h₁,h₂,←mul_sum]
end

theorem conv_bound {u v : ℕ → ℕ} (hu : ∀ n, u n ≤ 2^105) (hv : ∀ n, v n ≤ 2^105) {k : ℕ} (hk : k < 24) : conv u v k < 2^256 := by
  have h : conv u v k ≤ ∑ i ∈ Finset.range (k+1), 2^105*2^105 := sum_le_sum fun i _ => Nat.mul_le_mul (hu i) (hv _)
  rw [sum_const,card_range,smul_eq_mul] at h
  have h' : (k+1)*(2^105*2^105) ≤ 24*(2^105*2^105) := Nat.mul_le_mul_right _ (by omega)
  exact lt_of_le_of_lt (h.trans h') (by norm_num)
theorem mpv_eq {u v : ℕ → ℕ} (hu : ∀ n, u n ≤ 2^105) (hv : ∀ n, v n ≤ 2^105) : mpv (pf 256 24 u) (pf 256 24 v) = pf 256 24 (fun k => conv u v k/2^104) := by
  obtain ⟨r,hr⟩ := pf_mul_low (w:=256) (n:=24) (by norm_num) u v
  have h₁ : pf 256 24 (conv u v) < 2^(256*24) := Pan.pf_lt _ fun k hk => conv_bound hu hv hk
  have h₂ : pf 256 24 (fun _ => 2^256-2^104) < 2^(256*24) := Pan.pf_lt _ fun k _ => by norm_num
  have h : pf 256 24 u*pf 256 24 v&&&Pan.MP = 2^104*pf 256 24 (fun k => conv u v k/2^104) := by
    have hs := Pan.land_step (b:=r) (d:=0) h₁ h₂
    rw [mul_zero,add_zero,Nat.and_zero,mul_zero,add_zero] at hs
    rw [hr,MP_eq,hs,Pan.pf_land (fun k hk => conv_bound hu hv hk) (fun k _ => by norm_num),←Pan.pf_mul]
    exact Pan.pf_congr fun k hk => Pan.mask_high (by norm_num) (conv_bound hu hv hk)
  rw [mpv,h,Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel_left _ (by positivity)]

/-! ### Real sequences -/
def nm (f : ℕ → ℝ) : ℝ := ∑ n ∈ Finset.range 24, |f n|
theorem nm_nonneg (f : ℕ → ℝ) : 0 ≤ nm f := sum_nonneg fun _ _ => abs_nonneg _
theorem nm_add (f g : ℕ → ℝ) : nm (fun n => f n+g n) ≤ nm f+nm g := by
  unfold nm; rw [←sum_add_distrib]; exact sum_le_sum fun n _ => abs_add_le _ _
theorem nm_conv (f g : ℕ → ℝ) : nm (conv f g) ≤ nm f*nm g := by
  have h : ∀ k ∈ Finset.range 24, |conv f g k| ≤ ∑ i ∈ Finset.range 24, if i ≤ k then |f i| * |g (k-i)| else 0 := fun k hk => by
    have hk := Finset.mem_range.mp hk
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [←sum_filter]
    refine le_of_eq (sum_congr ?_ fun i _ => abs_mul _ _)
    ext i; simp only [Finset.mem_range,mem_filter]; omega
  refine (sum_le_sum h).trans ?_
  rw [sum_comm,nm,sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  rw [←sum_filter,←mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have e : ∑ k ∈ (Finset.range 24).filter (fun k => i ≤ k), |g (k-i)| = ∑ k ∈ Finset.range (24-i), |g k| := by
    refine sum_nbij' (fun k => k-i) (fun k => k+i) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_filter,Finset.mem_range] at hk ⊢; omega
    · intro k hk; simp only [mem_filter,Finset.mem_range] at hk ⊢; omega
    · intro k hk; simp only [mem_filter,Finset.mem_range] at hk; (try dsimp only); omega
    · intro k _; (try dsimp only); omega
    · intro k _; rfl
  rw [e]
  exact sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => abs_nonneg _
theorem conv_sub (f g f' g' : ℕ → ℝ) (k : ℕ) : conv f g k-conv f' g' k = conv (fun n => f n-f' n) g k+conv f' (fun n => g n-g' n) k := by
  unfold conv; rw [←sum_sub_distrib,←sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

/-- value of a digit -/
def rv (d : ℕ → ℕ) (n : ℕ) : ℝ := (d n:ℝ)/2^104
theorem rv_step {u v : ℕ → ℕ} {f g : ℕ → ℝ} : nm (fun k => rv (fun k => conv u v k/2^104) k-conv f g k) ≤
    nm (fun n => rv u n-f n)*(nm g+nm (fun n => rv v n-g n))+nm f*nm (fun n => rv v n-g n)+24/2^104 := by
  have h : ∀ k, |rv (fun k => conv u v k/2^104) k-conv (rv u) (rv v) k| ≤ 1/2^104 := fun k => by
    have e : conv (rv u) (rv v) k = ((conv u v k:ℕ):ℝ)/2^104/2^104 := by
      unfold conv rv; push_cast; rw [sum_div,sum_div]; exact sum_congr rfl fun _ _ => by ring
    have h₁ : ((conv u v k/2^104:ℕ):ℝ) ≤ ((conv u v k:ℕ):ℝ)/2^104 :=
      (Nat.cast_div_le (α:=ℝ) (m:=conv u v k) (n:=2^104)).trans (le_of_eq (by rw [Nat.cast_pow,Nat.cast_ofNat]))
    have h₂ : ((conv u v k:ℕ):ℝ)/2^104 < ((conv u v k/2^104:ℕ):ℝ)+1 := by
      rw [div_lt_iff₀ (by positivity)]
      have := Nat.lt_div_mul_add (a:=conv u v k) (b:=2^104) (by positivity)
      have h₃ : conv u v k < (conv u v k/2^104+1)*2^104 := by linarith
      exact_mod_cast h₃
    rw [e,rv,←sub_div,abs_div,abs_of_pos (show (0:ℝ) < 2^104 by positivity)]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (by positivity)
  have h' : nm (fun k => rv (fun k => conv u v k/2^104) k-conv (rv u) (rv v) k) ≤ 24/2^104 := by
    refine (sum_le_sum fun k _ => h k).trans (le_of_eq ?_)
    rw [sum_const,card_range]; norm_num
  have hv : nm (rv v) ≤ nm g+nm (fun n => rv v n-g n) := by
    have := nm_add g (fun n => rv v n-g n)
    simpa using this
  have e : (fun k => rv (fun k => conv u v k/2^104) k-conv f g k) = fun k => (rv (fun k => conv u v k/2^104) k-conv (rv u) (rv v) k)+
      (conv (fun n => rv u n-f n) (rv v) k+conv f (fun n => rv v n-g n) k) := by
    funext k; rw [←conv_sub]; ring
  rw [e]
  refine (nm_add _ _).trans ?_
  have h₁ := (nm_add (fun k => conv (fun n => rv u n-f n) (rv v) k) (fun k => conv f (fun n => rv v n-g n) k)).trans (add_le_add (nm_conv _ _) (nm_conv _ _))
  have h₂ := mul_le_mul_of_nonneg_left hv (nm_nonneg (fun n => rv u n-f n))
  linarith

/-- the exact digits -/
def ge (a x : ℝ) (n : ℕ) : ℝ := Real.exp a*x^n/n.factorial
theorem ge_conv (a b x y : ℝ) (k : ℕ) : conv (ge a x) (ge b y) k = ge (a+b) (x+y) k := by
  unfold conv ge
  rw [Real.exp_add,add_pow,mul_sum,sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc := Nat.choose_mul_factorial_mul_factorial hi
  have h₁ : (i.factorial:ℝ) ≠ 0 := by positivity
  have h₂ : ((k-i).factorial:ℝ) ≠ 0 := by positivity
  have h₃ : (k.factorial:ℝ) ≠ 0 := by positivity
  have hc' : (k.choose i:ℝ)*i.factorial*(k-i).factorial = k.factorial := by exact_mod_cast hc
  field_simp
  rw [←hc']; ring
theorem nm_ge (a : ℝ) {x : ℝ} (hx : 0 ≤ x) : nm (ge a x) ≤ Real.exp (a+x) := by
  have h := Real.sum_le_exp_of_nonneg hx 24
  have e : nm (ge a x) = Real.exp a*∑ n ∈ Finset.range 24, x^n/n.factorial := by
    unfold nm ge; rw [mul_sum]
    exact sum_congr rfl fun n _ => by rw [abs_of_nonneg (by positivity)]; ring
  rw [e,Real.exp_add]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
end PanPlan
end
