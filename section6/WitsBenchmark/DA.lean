/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PL3
public import WitsBenchmark.PRow

@[expose] public section

/-! Lane D, part A: values of packed numbers, linear forms, the reductions at the level of values. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
namespace PanD
open Polynomial Finset
open Pan (Pol pkz RC red N0 ep Has)

/-- the same definitions as in PanStatements -/
noncomputable def dig (G n : ℕ) : ℝ := (((G/2^(256*n)%2^256:ℕ):ℝ)-2^124)/2^104
noncomputable def val (G : ℕ) (v : ℝ) : ℝ := ∑ n ∈ Finset.range 24, dig G n*v^n

/-! ### Digits of sums -/
theorem sum_split (B m : ℕ) (d : ℕ → ℕ) : ∑ i ∈ range (m+1), d i*B^i = d 0+B*∑ i ∈ range m, d (i+1)*B^i := by
  rw [sum_range_succ',mul_sum,add_comm]
  congr 1
  · rw [pow_zero,mul_one]
  · exact sum_congr rfl fun i _ => by ring
theorem digit_pow {B : ℕ} (hB : 0 < B) : ∀ (n m : ℕ) (d : ℕ → ℕ), n < m → (∀ i < m, d i < B) → (∑ i ∈ range m, d i*B^i)/B^n%B = d n
  | _, 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | 0, m+1, d, _, hd => by
    rw [sum_split,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hd 0 (Nat.succ_pos _))]
  | n+1, m+1, d, h, hd => by
    rw [sum_split,pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hB,Nat.div_eq_of_lt (hd 0 (Nat.succ_pos _)),zero_add]
    exact digit_pow hB n m (fun i => d (i+1)) (Nat.lt_of_succ_lt_succ h) (fun i hi => hd _ (Nat.succ_lt_succ hi))
theorem digit_sum {n m : ℕ} {d : ℕ → ℕ} (h : n < m) (hd : ∀ i < m, d i < 2^256) : (∑ i ∈ range m, d i*2^(256*i))/2^(256*n)%2^256 = d n := by
  simp only [pow_mul]
  exact digit_pow (by positivity) n m d h hd
theorem sum_lt {m : ℕ} : ∀ {d : ℕ → ℕ}, (∀ i < m, d i < 2^256) → ∑ i ∈ range m, d i*2^(256*i) < 2^(256*m) := by
  induction m with
  | zero => intro d _; simp
  | succ m ih =>
    intro d hd
    rw [sum_range_succ,show 256*(m+1) = 256*m+256 by ring,pow_add]
    have h₁ := ih fun i hi => hd i (Nat.lt_succ_of_lt hi)
    have h₂ : d m+1 ≤ 2^256 := hd m (Nat.lt_succ_self _)
    have h₃ := Nat.mul_le_mul_right (2^(256*m)) h₂
    rw [add_mul,one_mul] at h₃
    rw [mul_comm (2^(256*m))]
    omega

/-! ### Values -/
theorem N0_sum : ((N0:ℕ):ℤ) = ∑ k ∈ range 24, 2^124*(2^256)^k := by decide +kernel
/-- a packed polynomial -/
def PN (U : ℕ) : Prop := ∃ p, Pol U p
theorem _root_.Pan.Pol.sumD {U : ℕ} {p : ℤ[X]} (h : Pol U p) : U = ∑ k ∈ range 24, (p.coeff k+2^124).toNat*2^(256*k) := by
  have h₀ : ∀ k, 0 ≤ p.coeff k+2^124 := fun k => by linarith [h.lo k]
  have e : ((∑ k ∈ range 24, (p.coeff k+2^124).toNat*2^(256*k) : ℕ):ℤ) = pkz p+N0 := by
    rw [Nat.cast_sum]
    rw [pkz,Pan.eval_eq (n:=24) (by norm_num) h.deg,N0_sum,←sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.cast_mul,Int.toNat_of_nonneg (h₀ k),Nat.cast_pow,pow_mul,Nat.cast_ofNat]; ring
  have := h.eq.trans e.symm
  exact_mod_cast this
theorem _root_.Pan.Pol.digitD {U : ℕ} {p : ℤ[X]} (h : Pol U p) {n : ℕ} (hn : n < 24) : U/2^(256*n)%2^256 = (p.coeff n+2^124).toNat := by
  conv_lhs => rw [h.sumD]
  refine digit_sum hn fun i _ => ?_
  have h₁ := h.lo i
  have h₂ := h.hi i
  rw [Int.toNat_lt (by linarith)]
  push_cast; linarith [show (2:ℤ)^124+2^124 ≤ 2^256 by norm_num]
theorem _root_.Pan.Pol.valD {U : ℕ} {p : ℤ[X]} (h : Pol U p) (v : ℝ) : val U v = aeval v p/2^104 := by
  rw [Pan.aeval_eq (n:=24) (by norm_num) h.deg,val,sum_div]
  refine sum_congr rfl fun n hn => ?_
  rw [dig,h.digitD (mem_range.mp hn)]
  have h₀ : 0 ≤ p.coeff n+2^124 := by linarith [h.lo n]
  have e : (((p.coeff n+2^124).toNat:ℕ):ℝ) = p.coeff n+2^124 := by
    have : (((p.coeff n+2^124).toNat:ℕ):ℤ) = p.coeff n+2^124 := Int.toNat_of_nonneg h₀
    exact_mod_cast this
  rw [e]; ring
theorem _root_.Pan.Pol.ltD {U : ℕ} {p : ℤ[X]} (h : Pol U p) : ∀ n < 24, U/2^(256*n)%2^256 < 2^125 := fun n hn => by
  rw [h.digitD hn,Int.toNat_lt (by linarith [h.lo n])]
  push_cast; linarith [h.hi n,show (2:ℤ)^124+2^124 = 2^125 by norm_num]
theorem has_val {U : ℕ} {f : ℝ → ℝ} {r : ℝ} (h : Has U f r) : PN U ∧ ∀ v, |v| ≤ 1 → |val U v-f v| ≤ r := by
  obtain ⟨p,hp,h⟩ := h
  exact ⟨⟨p,hp⟩,fun v hv => by rw [Pan.Pol.valD hp,abs_sub_comm]; exact h v hv⟩

/-! ### Linear forms: an integer that is the value at `2^256` of a polynomial with small coefficients -/
def Lin (D : ℕ) (x : ℤ) (A : ℤ) (f : ℝ → ℝ) : Prop :=
  ∃ q : ℤ[X], (∀ k, D ≤ k → q.coeff k = 0) ∧ (∀ k, |q.coeff k| ≤ A) ∧ x = pkz q ∧ ∀ v : ℝ, aeval v q = f v
namespace Lin
variable {D : ℕ} {x y A B : ℤ} {f g : ℝ → ℝ}
theorem of {U : ℕ} (h : PN U) : Lin 24 (U-N0) (2^124) (fun v => 2^104*val U v) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,hp.deg,hp.coeff_abs,by linarith [hp.eq],fun v => by show _ = 2^104*val U v; rw [Pan.Pol.valD hp]; field_simp⟩
theorem nonneg (h : Lin D x A f) : 0 ≤ A := let ⟨_,_,h,_⟩ := h; (abs_nonneg _).trans (h 0)
theorem add (h : Lin D x A f) (h' : Lin D y B g) : Lin D (x+y) (A+B) (fun v => f v+g v) := by
  obtain ⟨p,a,b,c,d⟩ := h
  obtain ⟨q,a',b',c',d'⟩ := h'
  exact ⟨p+q,fun k hk => by rw [coeff_add,a k hk,a' k hk,add_zero],fun k => by rw [coeff_add]; exact (abs_add_le _ _).trans (add_le_add (b k) (b' k)),
    by rw [c,c']; simp only [pkz,eval_add],fun v => by rw [map_add,d,d']⟩
theorem smul (h : Lin D x A f) (n : ℤ) : Lin D (n*x) (|n| * A) (fun v => n*f v) := by
  obtain ⟨p,a,b,c,d⟩ := h
  exact ⟨C n*p,fun k hk => by rw [coeff_C_mul,a k hk,mul_zero],fun k => by rw [coeff_C_mul,abs_mul]; exact mul_le_mul_of_nonneg_left (b k) (abs_nonneg _),
    by rw [c]; simp only [pkz,eval_mul,eval_C],fun v => by rw [map_mul,d,aeval_C]; simp⟩
theorem const (n : ℤ) {D : ℕ} (hD : 0 < D) : Lin D n |n| (fun _ => n) :=
  ⟨C n,fun k hk => by rw [coeff_C,if_neg (by omega)],fun k => by rw [coeff_C]; split_ifs <;> simp,by simp only [pkz,eval_C],
    fun v => by rw [aeval_C]; simp⟩
theorem zero : Lin D 0 0 (fun _ => 0) := ⟨0,fun k _ => coeff_zero k,fun k => by simp,by simp [pkz],fun v => by simp⟩
theorem mul (h : Lin 24 x A f) (h' : Lin 24 y B g) : Lin 48 (x*y) (24*(A*B)) (fun v => f v*g v) := by
  obtain ⟨p,a,b,c,d⟩ := h
  obtain ⟨q,a',b',c',d'⟩ := h'
  exact ⟨p*q,Pan.mul_coeff_zero a a',Pan.mul_coeff_abs a b b',by rw [c,c']; simp only [pkz,eval_mul],fun v => by rw [map_mul,d,d']⟩
theorem up (h : Lin 24 x A f) : Lin 48 x A f := by
  obtain ⟨p,a,b,c,d⟩ := h
  exact ⟨p,fun k hk => a k (by omega),b,c,d⟩
theorem mono (h : Lin D x A f) (hA : A ≤ B) : Lin D x B f := by
  obtain ⟨p,a,b,c,d⟩ := h
  exact ⟨p,a,fun k => (b k).trans hA,c,d⟩
theorem of_eq (h : Lin D x A f) (hg : ∀ v, g v = f v) : Lin D x A g := by rwa [show g = f from funext hg]
theorem cast (h : Lin D x A f) (hx : y = x) : Lin D y A f := hx ▸ h
end Lin

theorem ev_bound {v : ℝ} (hv : |v| ≤ 1) (k : ℕ) : |v^k| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hv
/-- **reduction of a linear form**: no digit is dropped, only the rounding remains -/
theorem red_lin {β : Sort*} {T M s t B : ℕ} (hc : RC T M s t B) (z : β) {a b : ℕ} (k : ℕ → β) {x : ℤ} {f : ℝ → ℝ} (h : Lin 24 x (2^254) f)
    (hE : (a:ℤ)-b = x+B) : red T M s z (Nat.sub a b) k = z ∨
      ∃ U, red T M s z (Nat.sub a b) k = k U ∧ PN U ∧ ∀ v : ℝ, |v| ≤ 1 → |val U v-f v/2^(s+104)| ≤ 24/2^104 := by
  obtain ⟨q,h₀,h₁,h₂,h₃⟩ := h
  have hq0 : ∀ k, 48 ≤ k → q.coeff k = 0 := fun k hk => h₀ k (by omega)
  have hp := Pan.bias_pos hc.hB hq0 h₁
  rw [h₂] at hE
  have hE' : ((Nat.sub a b:ℕ):ℤ) = pkz q+B := by
    rw [←hE] at hp ⊢; exact Nat.cast_sub (by exact_mod_cast sub_nonneg.mp hp)
  rcases Pan.red_ok hc.hT hc.hM hc.hB hc.hs hc.ht (z:=z) (k:=k) hq0 h₁ hE' with h | ⟨U,p,h₄,h₅,h₆,-⟩
  · exact Or.inl h
  refine Or.inr ⟨U,h₄,⟨p,h₅⟩,fun v hv => ?_⟩
  rw [Pan.Pol.valD h₅,←h₃,Pan.aeval_eq (n:=24) (by norm_num) h₅.deg,Pan.aeval_eq (n:=24) (by norm_num) h₀,sum_div,sum_div,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => 1/2^104) fun k hk => ?_).trans (by simp; norm_num))
  rw [h₆ k (mem_range.mp hk)]
  have hs : (0:ℤ) < 2^s := by positivity
  have e₁ := Int.emod_add_mul_ediv (q.coeff k) (2^s)
  have e₂ := Int.emod_nonneg (q.coeff k) hs.ne'
  have e₃ := Int.emod_lt_of_pos (q.coeff k) hs
  set m := q.coeff k%2^s
  set d := q.coeff k/2^s
  have e₄ : (q.coeff k:ℝ) = m+2^s*d := by rw [←e₁]; push_cast; ring
  have e₅ : (0:ℝ) ≤ m := by exact_mod_cast e₂
  have e₆ : (m:ℝ) ≤ 2^s := by exact_mod_cast e₃.le
  have : (d:ℝ)*v^k/2^104-(q.coeff k:ℝ)*v^k/2^(s+104) = -((m/2^s)*v^k/2^104) := by
    rw [e₄,pow_add]; field_simp; (try ring)
  rw [this,abs_neg,abs_div,abs_mul,abs_of_nonneg (div_nonneg e₅ (by positivity)),abs_of_pos (show (0:ℝ) < 2^104 by positivity)]
  exact div_le_div_of_nonneg_right (mul_le_one₀ ((div_le_one (by positivity)).mpr e₆) (abs_nonneg _) (ev_bound hv k)) (by positivity)
/-- **reduction of a product** -/
theorem red_mul {β : Sort*} {T M s t B : ℕ} (hc : RC T M s t B) (z : β) {a b : ℕ} (k : ℕ → β) {x : ℤ} {f : ℝ → ℝ} (h : Lin 48 x (2^254) f)
    (hE : (a:ℤ)-b = x+B) : red T M s z (Nat.sub a b) k = z ∨
      ∃ U, red T M s z (Nat.sub a b) k = k U ∧ PN U ∧ ∀ v : ℝ, |v| ≤ 1 → |val U v-f v/2^(s+104)| ≤ ep s t := by
  obtain ⟨q,h₀,h₁,h₂,h₃⟩ := h
  rw [h₂] at hE
  rcases Pan.red_has hc (z:=z) (k:=k) h₀ h₁ hE (f:=fun v => f v/2^(s+104)) (r:=0) (fun v _ => by rw [h₃]; simp) with h | ⟨U,h,h'⟩
  · exact Or.inl h
  · obtain ⟨a,b⟩ := has_val h'
    exact Or.inr ⟨U,h,a,fun v hv => by simpa using b v hv⟩
end PanD
