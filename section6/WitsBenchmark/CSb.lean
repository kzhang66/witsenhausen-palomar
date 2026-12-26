/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.B4_M

@[expose] public section

/-! Lane C, packed part: the residual test. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 2000000
namespace Pan
open Polynomial Finset
open PanPlan (Wide)

theorem small_t {E t : ℕ} (h : E &&& (RF - (R48 <<< t) <<< 1) = PP) : t ≤ 253 := by
  by_contra hh
  rw [← Nat.shiftLeft_add] at h
  rcases Nat.lt_or_ge 254 t with ht | ht
  · have : RF - R48 <<< (t+1) = 0 := by
      refine Nat.sub_eq_zero_of_le ?_
      calc RF = R48 <<< 256 := by decide +kernel
        _ ≤ _ := by rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [this, Nat.and_zero] at h; exact absurd h (by decide +kernel)
  · have ht' : t = 254 := by omega
    subst ht'
    have h1 := congrArg (Nat.testBit · 254) h
    beta_reduce at h1
    rw [Nat.testBit_and, show Nat.testBit (RF - R48 <<< (254+1)) 254 = false by decide +kernel, show Nat.testBit PP 254 = true by decide +kernel, Bool.and_false] at h1
    exact absurd h1 (by decide)

/-- **the residual test** -/
theorem small_ok {T N b t : ℕ} {pT pN B : ℤ[X]} (hT : Pol T pT) (hN : Pol N pN) (hB : Pol b B) (h : small T N b t = true) :
    ∀ k, |(pT*B-C (2^104)*pN).coeff k| ≤ 2^t := by
  rw [small, fc_eq] at h
  replace h := Nat.eq_of_beq_eq_true h
  replace h : (T*b+Nsq+(R48 <<< t+N8) - (N0*(T+b)+N <<< 104)) &&& (RF - (R48 <<< t) <<< 1) = PP := h
  have ht := small_t h
  have ht1 : (2:ℕ)^t ≤ 2^253 := Nat.pow_le_pow_right (by norm_num) ht
  have ht0 : (0:ℕ) < 2^t := by positivity
  set q : ℤ[X] := pT*B-C (2^104)*pN with hq
  have hq0 : ∀ k, 48 ≤ k → q.coeff k = 0 := fun k hk => by
    rw [hq, coeff_sub, coeff_C_mul, mul_coeff_zero hT.deg hB.deg k hk, hN.deg k (by omega), mul_zero, sub_zero]
  have hqb : ∀ k, |q.coeff k| ≤ 2^253 := fun k => by
    rw [hq, coeff_sub, coeff_C_mul]
    refine (abs_sub _ _).trans ((add_le_add (mul_coeff_abs hT.deg hT.coeff_abs hB.coeff_abs k) ?_).trans (show (24*(2^124*2^124)+2^104*2^124:ℤ) ≤ 2^253 by norm_num))
    rw [abs_mul, abs_of_pos (show (0:ℤ) < 2^104 by positivity)]; exact mul_le_mul_of_nonneg_left (hN.coeff_abs k) (by positivity)
  have ht1' : (2:ℤ)^t ≤ 2^253 := by exact_mod_cast ht1
  set bb : ℕ → ℕ := fun _ => 2^254+2^t with hbb
  set e : ℕ → ℕ := fun k => (q.coeff k + bb k).toNat with he
  have hnn : ∀ k, 0 ≤ q.coeff k + bb k := fun k => by
    have h1 := (abs_le.mp (hqb k)).1; simp only [hbb]; push_cast
    have h2 : (0:ℤ) ≤ 2^t := by positivity
    linarith
  have hee : ∀ k, (e k : ℤ) = q.coeff k + 2^254+2^t := fun k => by
    rw [he]; beta_reduce; rw [Int.toNat_of_nonneg (hnn k)]; simp only [hbb]; push_cast; ring
  have hlt : ∀ k, e k < 2^256 := fun k => by
    have h1 := hee k; have h2 := (abs_le.mp (hqb k)).2
    have : (e k : ℤ) < 2^256 := by rw [h1]; linarith
    exact_mod_cast this
  have hbbe : ((pf 256 48 bb : ℕ):ℤ) = PP + (R48 <<< t : ℕ) := by
    have h1 : R48 <<< t = pf 256 48 (fun _ => 2^t) := by
      rw [Nat.shiftLeft_eq, R48_eq, mul_comm, ← pf_mul]; exact pf_congr fun _ _ => mul_one _
    rw [h1, PP_eq, ← Nat.cast_add, c_pf_add]
  have hE : T*b+Nsq+(R48 <<< t+N8) - (N0*(T+b)+N <<< 104) = pf 256 48 e := by
    have h1 := pk_eq (n := 48) (by norm_num) hq0 (b := bb) (fun k _ => hnn k)
    rw [hbbe] at h1
    have h2 : pkz q = pkz pT*pkz B-2^104*pkz pN := by simp only [pkz, hq, eval_sub, eval_mul, eval_C]
    refine Nat.sub_eq_of_eq_add ?_
    have h3 := hT.eq; have h4 := hB.eq; have h5 := hN.eq
    rw [Nat.shiftLeft_eq N]   -- first: zify moves the cast through `<<<` in 4.36
    zify; rw [show ((pf 256 48 e:ℕ):ℤ) = _ from h1, h2, Nsq_eq, N8_eq]; push_cast; rw [h3, h4, h5]; ring
  have hM : RF - (R48 <<< t) <<< 1 = pf 256 48 (fun _ => 2^256-2^(t+1)) := by
    rw [← Nat.shiftLeft_add, Nat.shiftLeft_eq, R48_eq, mul_comm, ← pf_mul]
    refine Nat.sub_eq_of_eq_add ?_
    rw [c_pf_add, RF_eq]; refine pf_congr fun _ _ => ?_
    have : (2:ℕ)^(t+1) ≤ 2^256 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [hE, hM, PP_eq, pf_land (fun k _ => hlt k) (fun _ _ => Nat.sub_lt (by positivity) (by positivity))] at h
  have hdig := pf_inj (fun k _ => lt_of_le_of_lt Nat.and_le_left (hlt k)) (fun k _ => by norm_num) h
  intro k
  by_cases hk : k < 48
  · have h1 := digit_test (by omega) (hlt k) (hdig k hk)
    have h2 := hee k
    have h3 : (2^254:ℤ) ≤ e k := by exact_mod_cast h1.1
    have h4 : (e k:ℤ) < 2^254+2^(t+1) := by exact_mod_cast h1.2
    have h5 : (2:ℤ)^(t+1) = 2*2^t := by ring
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [hq0 k (by omega)]; simp

theorem small_val {pT pN B : ℤ[X]} {t : ℕ} (hT : ∀ k, 24 ≤ k → pT.coeff k = 0) (hN : ∀ k, 24 ≤ k → pN.coeff k = 0) (hB : ∀ k, 24 ≤ k → B.coeff k = 0)
    (h : ∀ k, |(pT*B-C (2^104)*pN).coeff k| ≤ 2^t) {v : ℝ} (hv : |v| ≤ 1) : |aeval v pT*aeval v B-2^104*aeval v pN| ≤ 48*2^t := by
  have h1 : aeval v pT*aeval v B-2^104*aeval v pN = aeval v (pT*B-C (2^104)*pN) := by
    have h2 : aeval v (C (2^104:ℤ)) = (2:ℝ)^104 := by rw [aeval_C, eq_intCast, Int.cast_pow, Int.cast_ofNat]
    rw [map_sub, map_mul, map_mul, h2]
  rw [h1, aeval_eq (n := 48) (by norm_num) fun k hk => by
    rw [coeff_sub, coeff_C_mul, mul_coeff_zero hT hB k hk, hN k (by omega), mul_zero, sub_zero]]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 2^t) fun k _ => ?_).trans (by simp))
  rw [abs_mul, abs_pow, ← mul_one ((2:ℝ)^t)]
  exact mul_le_mul (by exact_mod_cast h k) (pow_le_one₀ (abs_nonneg _) hv) (by positivity) (by positivity)

end Pan
