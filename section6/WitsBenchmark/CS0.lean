/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CSb

@[expose] public section

/-! Lane C, packed part: one step of the solver. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 2000000
namespace Pan
open Polynomial Finset
open PanPlan (Wide)

theorem red_cases (T M s E : ℕ) (k : ℕ → St) : red T M s .bad E k = .bad ∨ ∃ U, red T M s .bad E k = k U := by
  rw [red, fc_eq, gd_eq]; split_ifs
  · right; exact ⟨_, fc_eq _ _⟩
  · left; rfl

theorem gd_cases (b : Bool) (x : St) : gd b .bad x = .bad ∨ b = true ∧ gd b .bad x = x := by cases b; exact .inl rfl; exact .inr ⟨rfl, rfl⟩

/-- value of the exponent -/
theorem expo_ok {a m : ℕ} {T : ℤ[X]} (hT : Wide a T) (h0 : 0 ≤ T.coeff 0) :
    min 1 (16*((T.coeff 0:ℝ)*2^m/2^228)) ≤ (T.coeff 0:ℝ)*2^(expo a m)/2^228 := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
  have hd : Nat.land a X1 = n+2^255 := by
    show a &&& X1 = _
    rw [show X1 = 2^256-1 by decide +kernel, Nat.and_two_pow_sub_one_eq_mod, wide_digits hT]
    simp only [pf]; rw [Nat.add_mul_mod_self_left, hn]
    have h1 := (abs_le.mp (hT.2.1 0)).2; rw [hn] at h1
    have h2 : n ≤ 2^254 := by exact_mod_cast h1
    have h3 : (((n:ℕ):ℤ)+2^255).toNat = n+2^255 := by omega
    rw [h3]; exact Nat.mod_eq_of_lt (by norm_num at *; omega)
  have hx : Nat.shiftRight (Nat.shiftLeft (Nat.sub (Nat.land a X1) (Nat.shiftLeft 1 255)) m) 228 = n*2^m/2^228 := by
    rw [hd]; show ((n+2^255-1 <<< 255) <<< m) >>> 228 = _
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, Nat.add_sub_cancel]
  rw [expo, fc_eq, hx, hn]
  set x := n*2^m/2^228 with hxd
  have hx1 : x*2^228 ≤ n*2^m := Nat.div_mul_le_self _ _
  have hp : (0:ℝ) < 2^228 := by positivity
  push_cast
  by_cases hz : x = 0
  · have : Nat.beq x 0 = true := by rw [hz]; rfl
    rw [gd_eq, if_pos this]; refine (min_le_right _ _).trans (le_of_eq ?_)
    show _ = (n:ℝ)*2^(m+4)/2^228
    rw [pow_add]; ring
  · have : ¬ Nat.beq x 0 = true := fun h => hz (Nat.eq_of_beq_eq_true h)
    rw [gd_eq, if_neg this, gd_eq]
    refine (min_le_left _ _).trans ?_
    rw [le_div_iff₀ hp, one_mul]
    split_ifs with h16
    · have h2 : 16 ≤ x := Nat.le_of_ble_eq_true h16
      have h3 : 16*2^228 ≤ n*2^m := (Nat.mul_le_mul_right _ h2).trans hx1
      have h4 : (16:ℝ)*2^228 ≤ n*2^m := by exact_mod_cast h3
      show _ ≤ (n:ℝ)*2^(m-4)
      have h5 : (2:ℝ)^m ≤ 2^(m-4)*16 := by
        rw [show (16:ℝ) = 2^4 by norm_num, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have h6 : (n:ℝ)*2^m ≤ n*(2^(m-4)*16) := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
      linarith
    · have h2 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr hz
      have h3 : 1*2^228 ≤ n*2^m := (Nat.mul_le_mul_right _ h2).trans hx1
      have h4 : (1:ℝ)*2^228 ≤ n*2^m := by exact_mod_cast h3
      linarith

/-- what is known about the output of one mesh point -/
structure Out (t m : ℕ) (T N : ℤ[X]) (b d : ℕ) (B : ℤ[X]) : Prop where
  pol : Pol b B
  zero : 0 ≤ B.coeff 0 ∧ B.coeff 0 ≤ 2^120
  rest : ∀ k, 1 ≤ k → k < 24 → |B.coeff k| ≤ 2^(114-k)
  sq : Has d (fun v => (aeval v B/2^104)^2/2^16) 6e-15
  res : ∀ v : ℝ, |v| ≤ 1 → |aeval v T*2^m/2^228*(aeval v B/2^104)-aeval v N*2^m/2^228| ≤ 48*2^t/2^208+24/2^104*(|aeval v B/2^104|+1)

theorem sq_const : N0*N0+B20 = N0*N0+pf 256 48 (bd 120 172) := by rw [← rc20.hB]

theorem finish_ok {T N t e' qs bs e₁ q₁ b₁ : ℕ} {out out' : List (ℕ × ℕ)} {pT pN : ℤ[X]} (hT : Pol T pT) (hN : Pol N pN)
    (h : finish T N t e' qs bs out = .ok e₁ q₁ b₁ out') :
    e₁ = e' ∧ ∃ b d B, out' = (b,d)::out ∧ Pol b B ∧ (0 ≤ B.coeff 0 ∧ B.coeff 0 ≤ 2^120) ∧ (∀ k, 1 ≤ k → k < 24 → |B.coeff k| ≤ 2^(114-k)) ∧
      Has d (fun v => (aeval v B/2^104)^2/2^16) 6e-15 ∧ ∀ k, |(pT*B-C (2^104)*pN).coeff k| ≤ 2^t := by
  rw [finish, newQ, fc_eq, mrr] at h
  obtain h1 | ⟨U, h1⟩ := red_cases T4r M4 104 (Nat.sub (Nat.add (Nat.mul T (ex7 qs)) C4r) (Nat.mul N0 (Nat.add T (ex7 qs)))) (fun t_1 => mrr .bad (ex7 qs) (Nat.sub TW t_1) fun q => newB T N q bs fun b => gd (small T N b t) .bad (gd (range b) .bad (sq16 b fun d =>
    fc (push qs Y7 q) fun qs => fc (push bs Y9 b) fun bs => .ok e' qs bs ((b,d)::out))))
  · rw [h1] at h; cases h
  rw [h1, mrr] at h; clear h1
  obtain h1 | ⟨q, h1⟩ := red_cases T4r M4 104 (Nat.sub (Nat.add (Nat.mul (ex7 qs) (Nat.sub TW U)) C4r) (Nat.mul N0 (Nat.add (ex7 qs) (Nat.sub TW U)))) (fun q => newB T N q bs fun b => gd (small T N b t) .bad (gd (range b) .bad (sq16 b fun d =>
    fc (push qs Y7 q) fun qs => fc (push bs Y9 b) fun bs => .ok e' qs bs ((b,d)::out))))
  · rw [h1] at h; cases h
  rw [h1, newB, fc_eq, mrr] at h; clear h1 U
  generalize hk : (fun b => gd (small T N b t) St.bad (gd (range b) .bad (sq16 b fun d =>
    fc (push qs Y7 q) fun qs => fc (push bs Y9 b) fun bs => .ok e' qs bs ((b,d)::out)))) = K at h
  obtain h1 | ⟨U, h1⟩ := red_cases T4r M4 104 (Nat.sub (Nat.add (Nat.mul T (ex9 bs)) C4r) (Nat.mul N0 (Nat.add T (ex9 bs)))) (fun t => mrr .bad q (Nat.sub (Nat.add t N0) N) fun d => fc (Nat.land (Nat.sub (Nat.add (ex9 bs) N0) d) M0) K)
  · rw [h1] at h; cases h
  rw [h1, mrr] at h; clear h1
  obtain h1 | ⟨d, h1⟩ := red_cases T4r M4 104 (Nat.sub (Nat.add (Nat.mul q (Nat.sub (Nat.add U N0) N)) C4r) (Nat.mul N0 (Nat.add q (Nat.sub (Nat.add U N0) N)))) (fun d => fc (Nat.land (Nat.sub (Nat.add (ex9 bs) N0) d) M0) K)
  · rw [h1] at h; cases h
  rw [h1, fc_eq] at h; clear h1
  obtain ⟨B, hB⟩ := pol_mask (Nat.sub (Nat.add (ex9 bs) N0) d)
  set b := Nat.land (Nat.sub (Nat.add (ex9 bs) N0) d) M0
  clear_value b
  rw [← hk] at h; clear hk
  beta_reduce at h
  obtain h1 | ⟨hs, h1⟩ := gd_cases (small T N b t) (gd (range b) .bad (sq16 b fun d =>
    fc (push qs Y7 q) fun qs => fc (push bs Y9 b) fun bs => .ok e' qs bs ((b,d)::out)))
  · rw [h1] at h; cases h
  rw [h1] at h; clear h1
  obtain h1 | ⟨hr, h1⟩ := gd_cases (range b) (sq16 b fun d =>
    fc (push qs Y7 q) fun qs => fc (push bs Y9 b) fun bs => .ok e' qs bs ((b,d)::out))
  · rw [h1] at h; cases h
  rw [h1, sq16] at h; clear h1
  obtain ⟨hr1, hr2⟩ := range_ok hB hr
  obtain h1 | ⟨d, h1, hd⟩ := red_has rc20 (z := St.bad) (a := Nat.add (Nat.mul b b) (Nat.add (Nat.mul N0 N0) B20)) (b := Nat.mul N0 (Nat.shiftLeft b 1))
    (k := fun d => fc (push qs Y7 q) fun qs => fc (push bs Y9 b) fun bs => .ok e' qs bs ((b,d)::out)) (q := B*B)
    (f := fun v => (aeval v B/2^104)^2/2^16) (r := 0)
    (mul_coeff_zero hB.deg hB.deg) (fun k => (mul_coeff_abs hB.deg hB.coeff_abs hB.coeff_abs k).trans (by norm_num))
    (by show ((b*b+(N0*N0+B20):ℕ):ℤ)-((N0*b <<< 1:ℕ):ℤ) = _
        rw [Nat.shiftLeft_eq]; have h2 := hB.eq; push_cast; rw [h2, show pkz (B*B) = pkz B*pkz B from eval_mul]; ring)
    (fun v _ => by rw [map_mul, show (2:ℝ)^(120+104) = 2^104*2^104*2^16 by norm_num, abs_nonpos_iff]; field_simp; (try ring))
  · rw [h1] at h; cases h
  rw [h1, fc_eq, fc_eq] at h
  injection h with h1 h2 h3 h4
  exact ⟨h1.symm, b, d, B, h4.symm, hB, hr1, hr2, hd.mono (by rw [ep]; norm_num), small_ok hT hN hB hs⟩

/-- **one mesh point** -/
theorem solve_ok {hm t0 a n e qs bs e₁ q₁ b₁ : ℕ} {out out' : List (ℕ × ℕ)} {T N : ℤ[X]} (hT : Wide a T) (hN : Wide n N)
    (h : solve hm t0 a n (.ok e qs bs out) = .ok e₁ q₁ b₁ out') :
    e₁ = hm+expo a (e-hm) ∧ ∃ b d B, out' = (b,d)::out ∧ Out (t0+expo a (e-hm)) (expo a (e-hm)) T N b d B := by
  replace h : fc (expo a (Nat.sub e hm)) (fun m => gd (Nat.ble m 124) St.bad (fc (Nat.sub 124 m) fun s => fc (Nat.shiftLeft R24 (Nat.add s 124)) fun r =>
    fc (Nat.sub RF24 (Nat.shiftLeft r 1)) fun Mk => fc (Nat.shiftLeft M0 s) fun Me => lift s r Mk Me a fun T => lift s r Mk Me n fun N => fc (Nat.add hm m) fun e' => fc (rsc e e' qs) fun qs =>
      finish T N (Nat.add t0 m) e' qs bs out)) = .ok e₁ q₁ b₁ out' := h
  show e₁ = hm+expo a (Nat.sub e hm) ∧ ∃ b d B, out' = (b,d)::out ∧ Out (t0+expo a (Nat.sub e hm)) (expo a (Nat.sub e hm)) T N b d B
  generalize expo a (Nat.sub e hm) = m at h ⊢
  rw [fc_eq] at h
  obtain h1 | ⟨hm1, h1⟩ := gd_cases (Nat.ble m 124) (fc (Nat.sub 124 m) fun s => fc (Nat.shiftLeft R24 (Nat.add s 124)) fun r =>
    fc (Nat.sub RF24 (Nat.shiftLeft r 1)) fun Mk => fc (Nat.shiftLeft M0 s) fun Me => lift s r Mk Me a fun T => lift s r Mk Me n fun N => fc (Nat.add hm m) fun e' => fc (rsc e e' qs) fun qs =>
      finish T N (Nat.add t0 m) e' qs bs out)
  · rw [h1] at h; cases h
  rw [h1] at h; clear h1
  simp only [fc_eq] at h
  have hm2 : m ≤ 124 := Nat.le_of_ble_eq_true hm1
  have hs : Nat.sub 124 m ≤ 124 := Nat.sub_le _ _
  have hsm : (2:ℝ)^(Nat.sub 124 m) = 2^124/2^m := by
    rw [eq_div_iff (by positivity), ← pow_add]; congr 1; show 124-m+m = 124; omega
  set s := Nat.sub 124 m
  clear_value s
  obtain h1 | ⟨U, pT, h1, hU, hU'⟩ := lift_ok (k := fun T => lift s (Nat.shiftLeft R24 (Nat.add s 124)) (Nat.sub RF24 (Nat.shiftLeft (Nat.shiftLeft R24 (Nat.add s 124)) 1)) (Nat.shiftLeft M0 s) n fun N =>
    finish T N (Nat.add t0 m) (Nat.add hm m) (rsc e (Nat.add hm m) qs) bs out) hs hT
  · rw [h1] at h; cases h
  rw [h1] at h; clear h1
  obtain h1 | ⟨V, pN, h1, hV, hV'⟩ := lift_ok (k := fun N => finish U N (Nat.add t0 m) (Nat.add hm m) (rsc e (Nat.add hm m) qs) bs out) hs hN
  · rw [h1] at h; cases h
  rw [h1] at h; clear h1
  obtain ⟨h1, b, d, B, h2, h3, h4, h5, h6, h7⟩ := finish_ok hU hV h
  refine ⟨h1, b, d, B, h2, h3, h4, h5, h6, fun v hv => ?_⟩
  have k1 := small_val hU.deg hV.deg h3.deg h7 hv
  have k2 := lift_val hT.1 hU.deg hU' hv
  have k3 := lift_val hN.1 hV.deg hV' hv
  rw [hsm] at k2 k3
  set x := aeval v B
  set y := aeval v T
  set z := aeval v N
  set y' := aeval v pT
  set z' := aeval v pN
  have e1 : y*2^m/2^228*(x/2^104)-z*2^m/2^228 = (y'*x-2^104*z')/2^208+((y/(2^124/2^m)-y')*(x/2^104)-(z/(2^124/2^m)-z'))/2^104 := by
    field_simp; (try ring)
  rw [e1]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos (show (0:ℝ) < 2^208 by positivity)]; exact div_le_div_of_nonneg_right k1 (by positivity)
  · rw [abs_div, abs_of_pos (show (0:ℝ) < 2^104 by positivity), div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (by positivity)
    rw [abs_mul, mul_add, mul_one]; exact add_le_add (mul_le_mul_of_nonneg_right k2 (abs_nonneg _)) k3
end Pan
