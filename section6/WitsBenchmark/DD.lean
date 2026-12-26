/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.DP

@[expose] public section

/-! Lane D, part D: centring of the moments and the coefficients of the force and price polynomials. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace PanD
open Polynomial Finset
open Pan (Pol pkz RC red N0 ep dg fc fc_eq T4 M4 B4 K1 K1c K2a K2b K2c BK1 BK2 Pc Kc)

theorem val_cap {U : ℕ} (h : PN U) {v : ℝ} (hv : |v| ≤ 1) : |val U v| ≤ 2^25 := by
  obtain ⟨p,hp⟩ := h
  rw [hp.valD,Pan.aeval_eq (n:=24) (by norm_num) hp.deg,abs_div,abs_of_pos (show (0:ℝ) < 2^104 by positivity),div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => (2:ℝ)^124) fun k _ => ?_).trans (by rw [sum_const,card_range]; norm_num))
  rw [abs_mul]
  have : |(p.coeff k:ℝ)| ≤ 2^124 := by exact_mod_cast hp.coeff_abs k
  exact (mul_le_mul this (ev_bound hv k) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
theorem val_N0 (v : ℝ) : val N0 v = 0 := by
  have h : Pol N0 0 := ⟨fun k _ => by simp,fun k => by simp,fun k => by simp,by simp [pkz]⟩
  rw [h.valD]; simp
theorem pn_N0 : PN N0 := ⟨0,fun k _ => by simp,fun k => by simp,fun k => by simp,by simp [pkz]⟩

/-! ### Centring -/
/-- exact centred moments from the moments `m`, `d` and the weight `z`; `x` = 4 × centre -/
noncomputable def Bn (x : ℕ) (m z : ℕ) (v : ℝ) : ℝ := 2^16/540*val m v-x/540*(z/2^104)
noncomputable def Dn (x : ℕ) (m d z : ℕ) (v : ℝ) : ℝ := 2^32/540^2*val d v-2*(x/540)*(2^16/540*val m v)+(x/540)^2*(z/2^104)

theorem fl_err {k a b : ℕ} {A B : ℝ} (hA : (a:ℝ) = A) (hB : (b:ℝ) = B) (h : k = a/b) (hb : 0 < b) : |(k:ℝ)-A/B| ≤ 1 := by
  rw [←hA,←hB]
  have h₁ := Nat.div_add_mod a b
  have h₂ := Nat.mod_lt a hb
  rw [←h] at h₁
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have h₃ : (b:ℝ)*k+(a%b:ℕ) = a := by exact_mod_cast h₁
  have h₄ : ((a%b:ℕ):ℝ) ≤ b := by exact_mod_cast h₂.le
  have h₅ : (0:ℝ) ≤ (a%b:ℕ) := Nat.cast_nonneg _
  rw [show (k:ℝ)-a/b = -((a%b:ℕ)/b) by rw [←h₃]; field_simp; (try ring),abs_neg,abs_of_nonneg (by positivity)]
  exact (div_le_one hb').mpr h₄

variable {x m d z : ℕ}
theorem cent_b (hx : x ≤ 2^16) (hz : z ≤ 2^117) (hm : PN m) (k : ℕ → Bool) :
    red T4 M4 104 false (Nat.sub (Nat.add (Nat.mul m K1) BK1) (Nat.mul (Nat.mul x z) K1c)) k = false ∨
    ∃ U, red T4 M4 104 false (Nat.sub (Nat.add (Nat.mul m K1) BK1) (Nat.mul (Nat.mul x z) K1c)) k = k U ∧ Near U (Bn x m z) (1/2^70) := by
  have e₁ : ((BK1:ℕ):ℤ) = B4-N0*K1 := by decide +kernel
  have k₁ : (K1:ℤ) ≤ 2^111 := by decide +kernel
  have k₂ : (K1c:ℤ) ≤ 2^95 := by decide +kernel
  have hc : 0 ≤ (K1:ℤ) := Int.natCast_nonneg _
  have hxz : ((x*z*K1c:ℕ):ℤ) ≤ 2^16*2^117*2^95 := by
    have : x*z*K1c ≤ 2^16*2^117*2^95 := Nat.mul_le_mul (Nat.mul_le_mul hx hz) (by exact_mod_cast k₂)
    exact_mod_cast this
  have l := ((Lin.of hm).smul K1).add (Lin.const (-(x*z*K1c:ℕ):ℤ) (D:=24) (by norm_num))
  rcases red_lin Pan.rc4 false k (l.mono (by
      rw [abs_of_nonneg hc,abs_neg,abs_of_nonneg (Int.natCast_nonneg _)]
      have := mul_le_mul_of_nonneg_right k₁ (by norm_num : (0:ℤ) ≤ 2^124)
      linarith [show (2:ℤ)^111*2^124+2^16*2^117*2^95 ≤ 2^254 by norm_num])) (a:=m*K1+BK1) (b:=x*z*K1c) (by
      rw [Nat.cast_add,e₁]; push_cast; ring) with h | ⟨U,h₁,h₂,h₃⟩
  · exact Or.inl h
  refine Or.inr ⟨U,h₁,h₂,fun v hv => ?_⟩
  have h₄ := h₃ v hv
  have c₁ : |(K1:ℝ)-2^120/540| ≤ 1 := fl_err (by norm_num) (by norm_num) (k:=K1) (a:=2^120) (b:=540) (by decide +kernel) (by norm_num)
  have c₂ : |(K1c:ℝ)-2^104/540| ≤ 1 := fl_err (by norm_num) (by norm_num) (k:=K1c) (a:=2^104) (b:=540) (by decide +kernel) (by norm_num)
  have hc := val_cap hm hv
  have hxz' : (x:ℝ)*z ≤ 2^133 := by
    have : x*z ≤ 2^16*2^117 := Nat.mul_le_mul hx hz
    exact_mod_cast this.trans_eq (by norm_num)
  have hxz0 : (0:ℝ) ≤ (x:ℝ)*z := by positivity
  push_cast at h₄
  unfold Bn
  generalize val m v = M at *
  generalize val U v = W at *
  generalize (K1:ℝ) = a at *
  generalize (K1c:ℝ) = b at *
  have e : W-(2^16/540*M-x/540*(z/2^104)) = (W-(a*(2^104*M)+-(x*z*b))/2^(104+104))+((a-2^120/540)*M/2^104-(b-2^104/540)*(x*z)/2^208) := by
    field_simp; (try ring)
  rw [e]
  have t₁ : |(a-2^120/540)*M/2^104| ≤ 1*2^25/2^104 := by
    rw [abs_div,abs_mul,abs_of_pos (show (0:ℝ) < 2^104 by positivity)]
    exact div_le_div_of_nonneg_right (mul_le_mul c₁ hc (abs_nonneg _) (by norm_num)) (by positivity)
  have t₂ : |(b-2^104/540)*(x*z)/2^208| ≤ 1*2^133/2^208 := by
    rw [abs_div,abs_mul,abs_of_pos (show (0:ℝ) < 2^208 by positivity),abs_of_nonneg hxz0]
    exact div_le_div_of_nonneg_right (mul_le_mul c₂ hxz' hxz0 (by norm_num)) (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add h₄ ((abs_sub _ _).trans (add_le_add t₁ t₂))).trans ?_)
  norm_num
theorem cent_d (hx : x ≤ 2^16) (hz : z ≤ 2^117) (hm : PN m) (hd : PN d) (k : ℕ → Bool) :
    red T4 M4 104 false (Nat.sub (Nat.add (Nat.add (Nat.mul d K2a) BK2) (Nat.add (Nat.mul (Nat.mul (Nat.mul x z) x) K2c) (Nat.mul N0 (Nat.mul x K2b))))
      (Nat.mul m (Nat.mul x K2b))) k = false ∨
    ∃ U, red T4 M4 104 false (Nat.sub (Nat.add (Nat.add (Nat.mul d K2a) BK2) (Nat.add (Nat.mul (Nat.mul (Nat.mul x z) x) K2c) (Nat.mul N0 (Nat.mul x K2b))))
      (Nat.mul m (Nat.mul x K2b))) k = k U ∧ Near U (Dn x m d z) (1/2^58) := by
  have e₁ : ((BK2:ℕ):ℤ) = B4-N0*K2a := by decide +kernel
  have k₁ : (K2a:ℤ) ≤ 2^118 := by decide +kernel
  have k₂ : (K2c:ℤ) ≤ 2^86 := by decide +kernel
  have k₃ : (K2b:ℤ) ≤ 2^103 := by decide +kernel
  have hc : 0 ≤ (K2a:ℤ) := Int.natCast_nonneg _
  have hxz : ((x*z*x*K2c:ℕ):ℤ) ≤ 2^16*2^117*2^16*2^86 := by
    have : x*z*x*K2c ≤ 2^16*2^117*2^16*2^86 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hx hz) hx) (by exact_mod_cast k₂)
    exact_mod_cast this
  have hxk : ((x*K2b:ℕ):ℤ) ≤ 2^16*2^103 := by
    have : x*K2b ≤ 2^16*2^103 := Nat.mul_le_mul hx (by exact_mod_cast k₃)
    exact_mod_cast this
  have l := (((Lin.of hd).smul K2a).add ((Lin.of hm).smul (-(x*K2b:ℕ):ℤ))).add (Lin.const ((x*z*x*K2c:ℕ):ℤ) (D:=24) (by norm_num))
  rcases red_lin Pan.rc4 false k (l.mono (by
      rw [abs_of_nonneg hc,abs_neg,abs_of_nonneg (Int.natCast_nonneg _),abs_of_nonneg (Int.natCast_nonneg _)]
      have := mul_le_mul_of_nonneg_right k₁ (by norm_num : (0:ℤ) ≤ 2^124)
      have := mul_le_mul_of_nonneg_right hxk (by norm_num : (0:ℤ) ≤ 2^124)
      linarith [show (2:ℤ)^118*2^124+2^16*2^103*2^124+2^16*2^117*2^16*2^86 ≤ 2^254 by norm_num]))
      (a:=d*K2a+BK2+(x*z*x*K2c+N0*(x*K2b))) (b:=m*(x*K2b)) (by
      rw [Nat.cast_add,Nat.cast_add,e₁]; push_cast; ring) with h | ⟨U,h₁,h₂,h₃⟩
  · exact Or.inl h
  refine Or.inr ⟨U,h₁,h₂,fun v hv => ?_⟩
  have h₄ := h₃ v hv
  have c₁ : |(K2a:ℝ)-2^136/540^2| ≤ 1 := fl_err (by norm_num) (by norm_num) (k:=K2a) (a:=2^136) (b:=540^2) (by decide +kernel) (by norm_num)
  have c₂ : |(K2c:ℝ)-2^104/540^2| ≤ 1 := fl_err (by norm_num) (by norm_num) (k:=K2c) (a:=2^104) (b:=540^2) (by decide +kernel) (by norm_num)
  have c₃ : |(K2b:ℝ)-2^121/540^2| ≤ 1 := fl_err (by norm_num) (by norm_num) (k:=K2b) (a:=2^121) (b:=540^2) (by decide +kernel) (by norm_num)
  have hc := val_cap hm hv
  have hc' := val_cap hd hv
  have hx' : (x:ℝ) ≤ 2^16 := by exact_mod_cast hx
  have hx0 : (0:ℝ) ≤ x := Nat.cast_nonneg _
  have hxz' : (x:ℝ)*z*x ≤ 2^149 := by
    have : x*z*x ≤ 2^16*2^117*2^16 := Nat.mul_le_mul (Nat.mul_le_mul hx hz) hx
    exact_mod_cast this.trans_eq (by norm_num)
  have hxz0 : (0:ℝ) ≤ (x:ℝ)*z*x := by positivity
  push_cast at h₄
  unfold Dn
  generalize val m v = M at *
  generalize val d v = N at *
  generalize val U v = W at *
  generalize (K2a:ℝ) = a at *
  generalize (K2c:ℝ) = b at *
  generalize (K2b:ℝ) = c at *
  have e : W-(2^32/540^2*N-2*(x/540)*(2^16/540*M)+(x/540)^2*(z/2^104)) =
      (W-(a*(2^104*N)+-(x*c)*(2^104*M)+x*z*x*b)/2^(104+104))+(((a-2^136/540^2)*N/2^104-(c-2^121/540^2)*(x*M)/2^104)+(b-2^104/540^2)*(x*z*x)/2^208) := by
    field_simp; (try ring)
  rw [e]
  have t₁ : |(a-2^136/540^2)*N/2^104| ≤ 1*2^25/2^104 := by
    rw [abs_div,abs_mul,abs_of_pos (show (0:ℝ) < 2^104 by positivity)]
    exact div_le_div_of_nonneg_right (mul_le_mul c₁ hc' (abs_nonneg _) (by norm_num)) (by positivity)
  have t₂ : |(b-2^104/540^2)*(x*z*x)/2^208| ≤ 1*2^149/2^208 := by
    rw [abs_div,abs_mul,abs_of_pos (show (0:ℝ) < 2^208 by positivity),abs_of_nonneg hxz0]
    exact div_le_div_of_nonneg_right (mul_le_mul c₂ hxz' hxz0 (by norm_num)) (by positivity)
  have t₃ : |(c-2^121/540^2)*(x*M)/2^104| ≤ 1*(2^16*2^25)/2^104 := by
    rw [abs_div,abs_mul,abs_mul (x:ℝ),abs_of_pos (show (0:ℝ) < 2^104 by positivity),abs_of_nonneg hx0]
    exact div_le_div_of_nonneg_right (mul_le_mul c₃ (mul_le_mul hx' hc (abs_nonneg _) (by positivity)) (by positivity) (by norm_num)) (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add h₄ ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add t₁ t₃)) t₂))).trans ?_)
  norm_num

theorem cent_ok (hx : x ≤ 2^16) {ms ds zs : ℕ → ℕ} : ∀ (N : ℕ) (B D : List ℕ) (k : List ℕ → List ℕ → Bool),
    (∀ n < N, zs n ≤ 2^117 ∧ PN (ms n) ∧ PN (ds n)) →
    Pan.cent x (desc 0 N ms) (desc 0 N ds) (desc 0 N zs) B D k = false ∨ ∃ b e : ℕ → ℕ,
      Pan.cent x (desc 0 N ms) (desc 0 N ds) (desc 0 N zs) B D k = k (asc 0 N b++B) (asc 0 N e++D) ∧
      ∀ n < N, Near (b n) (Bn x (ms n) (zs n)) (1/2^70) ∧ Near (e n) (Dn x (ms n) (ds n) (zs n)) (1/2^58)
  | 0, B, D, k, _ => Or.inr ⟨fun _ => 0,fun _ => 0,rfl,fun n hn => absurd hn (Nat.not_lt_zero _)⟩
  | N+1, B, D, k, h => by
    obtain ⟨h₁,h₂,h₃⟩ := h N (Nat.lt_succ_self N)
    have e : ∀ m d z (l l' l'' : List ℕ), Pan.cent x (m::l) (d::l') (z::l'') B D k = fc (Nat.mul x z) fun xz =>
      red T4 M4 104 false (Nat.sub (Nat.add (Nat.mul m K1) BK1) (Nat.mul xz K1c)) fun b' =>
      fc (Nat.mul x K2b) fun xk => red T4 M4 104 false (Nat.sub (Nat.add (Nat.add (Nat.mul d K2a) BK2) (Nat.add (Nat.mul (Nat.mul xz x) K2c) (Nat.mul N0 xk)))
        (Nat.mul m xk)) fun d' => Pan.cent x l l' l'' (b'::B) (d'::D) k := fun _ _ _ _ _ _ => rfl
    rw [desc_succ,desc_succ,desc_succ,zero_add,e,fc_eq]
    rcases cent_b hx h₁ h₂ (fun b' => fc (Nat.mul x K2b) fun xk => red T4 M4 104 false (Nat.sub (Nat.add (Nat.add (Nat.mul (ds N) K2a) BK2)
      (Nat.add (Nat.mul (Nat.mul (Nat.mul x (zs N)) x) K2c) (Nat.mul N0 xk))) (Nat.mul (ms N) xk)) fun d' =>
      Pan.cent x (desc 0 N ms) (desc 0 N ds) (desc 0 N zs) (b'::B) (d'::D) k) with h₄ | ⟨U,h₄,hU⟩
    · exact Or.inl h₄
    rw [h₄,fc_eq]
    rcases cent_d hx h₁ h₂ h₃ (fun d' => Pan.cent x (desc 0 N ms) (desc 0 N ds) (desc 0 N zs) (U::B) (d'::D) k) with h₅ | ⟨W,h₅,hW⟩
    · exact Or.inl h₅
    rw [h₅]
    rcases cent_ok hx N (U::B) (W::D) k fun n hn => h n (Nat.lt_succ_of_lt hn) with h₆ | ⟨b,c,h₆,h₇⟩
    · exact Or.inl h₆
    refine Or.inr ⟨fun n => if n = N then U else b n,fun n => if n = N then W else c n,h₆.trans ?_,fun n hn => ?_⟩
    · have a₁ : ∀ (g : ℕ → ℕ) (V : ℕ) (l : List ℕ), asc 0 (N+1) (fun n => if n = N then V else g n)++l = asc 0 N g++V::l := fun g V l => by
        have : asc 0 (N+1) (fun n => if n = N then V else g n) = asc 0 N (fun n => if n = N then V else g n)++[V] := by
          unfold asc; rw [List.range'_concat]; simp
        rw [this,List.append_assoc,asc_congr (g:=g) fun i _ hi => by rw [if_neg (by omega)]]; rfl
      rw [a₁,a₁]
    · (try dsimp only)
      split_ifs with c
      · rw [c]; exact ⟨hU,hW⟩
      · exact h₇ n (by omega)
end PanD
