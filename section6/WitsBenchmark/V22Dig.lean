/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V22Fin

@[expose] public section

/-! Lanes of a packed number: splitting, masks, exclusive or, reading one digit. -/
namespace W22
open W19 Finset
set_option autoImplicit false

theorem encN_split (K a b : ℕ) (u : ℕ → ℕ) :
    encN K (a+b) u = encN K a u + 2^(K*a) * encN K b (fun s => u (a+s)) := by
  unfold encN
  rw [sum_range_add,mul_sum]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [pow_add,pow_mul]
  ring
theorem enc_split (K a b : ℕ) (f : ℕ → ℤ) :
    enc K (a+b) f = enc K a f + 2^(K*a) * enc K b (fun s => f (a+s)) := by
  unfold enc
  rw [sum_range_add,mul_sum]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [pow_add,pow_mul]
  ring
theorem encN_lt {K L : ℕ} {u : ℕ → ℕ} (h : ∀ s < L, u s < 2^K) : encN K L u < 2^(K*L) := by
  induction L with
  | zero => simp [encN]
  | succ L ih =>
    have h₁ := ih fun s hs => h s (Nat.lt_succ_of_lt hs)
    have h₂ := h L (Nat.lt_succ_self L)
    have h₃ : encN K (L+1) u = encN K L u + u L*2^(K*L) := by
      unfold encN
      rw [sum_range_succ,pow_mul]
    rw [h₃,Nat.mul_succ,pow_add]
    have h₄ : (u L+1)*2^(K*L) ≤ 2^K*2^(K*L) := Nat.mul_le_mul_right _ h₂
    rw [mul_comm (2^(K*L))]
    linarith
theorem encN_add' (K L : ℕ) (u v : ℕ → ℕ) : encN K L u + encN K L v = encN K L (fun s => u s+v s) := by
  unfold encN
  rw [←sum_add_distrib]
  exact sum_congr rfl fun s _ => by ring
theorem encN_sub' {K L : ℕ} {u v : ℕ → ℕ} (h : ∀ s < L, v s ≤ u s) :
    encN K L u - encN K L v = encN K L (fun s => u s-v s) := by
  have h₁ : encN K L (fun s => u s-v s) + encN K L v = encN K L u := by
    rw [encN_add']
    exact encN_congr fun s hs => Nat.sub_add_cancel (h s hs)
  omega
theorem encN_mul' (K L c : ℕ) (u : ℕ → ℕ) : encN K L u*c = encN K L (fun s => u s*c) := by
  unfold encN
  rw [sum_mul]
  exact sum_congr rfl fun s _ => by ring
theorem ones_eq (K L : ℕ) : ones K L = encN K L (fun _ => 1) := rfl

/-- The first lanes. -/
theorem encN_low {K a b : ℕ} {u : ℕ → ℕ} (h : ∀ s < a, u s < 2^K) :
    encN K (a+b) u &&& (2^(K*a)-1) = encN K a u := by
  rw [encN_split,Nat.and_two_pow_sub_one_eq_mod,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (encN_lt h)]
/-- The lanes from `a` on. -/
theorem encN_high {K a b : ℕ} {u : ℕ → ℕ} (h : ∀ s < a, u s < 2^K) :
    encN K (a+b) u >>> (K*a) = encN K b (fun s => u (a+s)) := by
  rw [encN_split,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (encN_lt h),zero_add]
theorem encN_digit {K L l : ℕ} {u : ℕ → ℕ} (h : ∀ s < L, u s < 2^K) (hl : l < L) :
    (encN K L u >>> (K*l)) &&& (2^K-1) = u l := by
  obtain ⟨b,rfl⟩ : ∃ b, L = l+(b+1) := ⟨L-l-1,by omega⟩
  rw [encN_high fun s hs => h s (by omega),encN_succ,Nat.and_two_pow_sub_one_eq_mod,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (h _ (by omega)),add_zero]
theorem encN_inj {K L : ℕ} {u v : ℕ → ℕ} (hu : ∀ s < L, u s < 2^K) (hv : ∀ s < L, v s < 2^K)
    (h : encN K L u = encN K L v) : ∀ l < L, u l = v l := fun l hl => by
  rw [←encN_digit hu hl,h,encN_digit hv hl]

theorem xor_step {K a b : ℕ} (A C : ℕ) (ha : a < 2^K) (hb : b < 2^K) :
    (a + 2^K*A) ^^^ (b + 2^K*C) = (a ^^^ b) + 2^K*(A ^^^ C) := by
  have hp : 0 < 2^K := by positivity
  have hm : ((a + 2^K*A) ^^^ (b + 2^K*C)) % 2^K = a ^^^ b := by
    rw [Nat.xor_mod_two_pow,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
  have hd : ((a + 2^K*A) ^^^ (b + 2^K*C)) / 2^K = A ^^^ C := by
    rw [←Nat.shiftRight_eq_div_pow,Nat.shiftRight_xor_distrib,Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ hp,Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb,zero_add,zero_add]
  have h := Nat.mod_add_div ((a + 2^K*A) ^^^ (b + 2^K*C)) (2^K)
  rw [hm,hd] at h
  exact h.symm
theorem encN_xor {K : ℕ} (L : ℕ) (u v : ℕ → ℕ) (hu : ∀ s < L, u s < 2^K) (hv : ∀ s < L, v s < 2^K) :
    encN K L u ^^^ encN K L v = encN K L (fun s => u s ^^^ v s) := by
  induction L generalizing u v with
  | zero => simp [encN]
  | succ L ih =>
    rw [encN_succ,encN_succ,encN_succ,xor_step _ _ (hu 0 (Nat.succ_pos _)) (hv 0 (Nat.succ_pos _)),
      ih _ _ (fun s hs => hu (s+1) (Nat.succ_lt_succ hs)) (fun s hs => hv (s+1) (Nat.succ_lt_succ hs))]
/-- Shift all lanes and keep the bits of a mask. -/
theorem shift_and {K q : ℕ} (hq : q ≤ K) (L : ℕ) (u c : ℕ → ℕ) (hu : ∀ s < L, u s < 2^K)
    (hc : ∀ s < L, c s < 2^(K-q)) : (encN K L u >>> q) &&& encN K L c = encN K L (fun s => (u s/2^q) &&& c s) := by
  have hK : 2^(K-q) ≤ 2^K := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have hp : 0 < 2^(K-q) := by positivity
  have h₁ : ones K L*(2^(K-q)-1) &&& encN K L c = encN K L c := by
    rw [ones_mul,encN_and L _ _ (fun s _ => by omega) (fun s hs => lt_of_lt_of_le (hc s hs) hK)]
    refine encN_congr fun s hs => ?_
    rw [Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (hc s hs)]
  rw [←h₁,←Nat.and_assoc,shift_mask hq L u hu,encN_and L _ _ ?_ (fun s hs => lt_of_lt_of_le (hc s hs) hK)]
  intro s hs
  exact lt_of_le_of_lt (Nat.div_le_self _ _) (hu s hs)

/-- The absolute value of a biased digit, one less for negative ones. -/
def nabs (d : ℤ) : ℕ := if 0 ≤ d then d.toNat else (-d-1).toNat
theorem nabs_le (d : ℤ) : (nabs d:ℤ) ≤ |d| := by
  unfold nabs
  split_ifs with h
  · rw [Int.toNat_of_nonneg h]; exact le_abs_self d
  · rw [Int.toNat_of_nonneg (by omega),abs_of_neg (by omega)]; omega
theorem le_nabs (d : ℤ) : |d| ≤ (nabs d:ℤ) + (if d = 0 then 0 else 1) := by
  unfold nabs
  split_ifs with h h' <;> first
    | (rw [Int.toNat_of_nonneg h,abs_of_nonneg h]; omega)
    | (rw [Int.toNat_of_nonneg (by omega),abs_of_neg (by omega)]; omega)
theorem nabs_digit {κ : ℕ} {d : ℤ} (hd : |d| < 2^κ) :
    ((d+2^κ).toNat &&& (2^κ-1)) ^^^ ((2^κ-1) - (((d+2^κ).toNat/2^κ) &&& 1)*(2^κ-1)) = nabs d := by
  have h := abs_lt.mp hd
  have hp : 0 < 2^κ := by positivity
  have hc : ((2^κ:ℕ):ℤ) = 2^κ := by push_cast; rfl
  unfold nabs
  split_ifs with h0
  · obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hm : m < 2^κ := by exact_mod_cast h.2
    have he : ((m:ℤ) + 2^κ).toNat = m + 2^κ*1 := by
      have : ((m:ℤ) + 2^κ) = ((m + 2^κ*1:ℕ):ℤ) := by push_cast; ring
      rw [this,Int.toNat_natCast]
    rw [he,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hm,Nat.and_two_pow_sub_one_eq_mod,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm]
    simp
  · obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -d-1)
    have hd' : d = -(m:ℤ)-1 := by omega
    subst hd'
    have hm' : m+1 ≤ 2^κ := by
      have : (m:ℤ)+1 < 2^κ := by linarith [h.1]
      rw [←hc] at this
      exact_mod_cast this.le
    have he : (-(m:ℤ)-1 + 2^κ).toNat = 2^κ-1-m := by rw [←hc]; omega
    have hs : (-(-(m:ℤ)-1)-1).toNat = m := by omega
    rw [he,hs,Nat.div_eq_of_lt (by omega),Nat.zero_and,zero_mul,Nat.sub_zero,Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by omega)]
    have h₁ : (2^κ-1-m) ^^^ (2^κ-1) = 2^κ-1-(2^κ-1-m) := by
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
      have h₂ : 2^κ-1-(2^κ-1-m) = 2^κ-((2^κ-1-m)+1) := by omega
      rw [h₂,Nat.testBit_two_pow_sub_succ (by omega)]
      by_cases hi : i < κ
      · simp [hi]
      · have h₃ : (2^κ-1-m).testBit i = false := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (by omega : 2^κ-1-m < 2^κ) (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi)))
        simp [hi,h₃]
    rw [h₁]
    omega
theorem toNat_lt {κ : ℕ} {d : ℤ} (hd : |d| < 2^κ) {K : ℕ} (hK : κ < K) : (d+2^κ).toNat < 2^K :=
  lt_of_lt_of_le (raised_lt hd) (Nat.pow_le_pow_right (by norm_num) hK)
/-- Absolute values of all lanes at once. -/
theorem abs_lanes {K κ L : ℕ} (hκ : κ < K) {d : ℕ → ℤ} (hd : ∀ l < L, |d l| < 2^κ) :
    (encN K L (fun l => (d l+2^κ).toNat) &&& encN K L (fun _ => 2^κ-1)) ^^^
      (encN K L (fun _ => 2^κ-1) - ((encN K L (fun l => (d l+2^κ).toNat) >>> κ) &&& encN K L (fun _ => 1))*(2^κ-1)) =
    encN K L (fun l => nabs (d l)) := by
  have hp : 0 < 2^κ := by positivity
  have hK : 2^κ ≤ 2^K := Nat.pow_le_pow_right (by norm_num) hκ.le
  have hu : ∀ l < L, (d l+2^κ).toNat < 2^K := fun l hl => toNat_lt (hd l hl) hκ
  have h1 : ∀ x : ℕ, (x &&& 1) ≤ 1 := fun x => Nat.and_le_right
  rw [shift_and hκ.le L _ _ hu fun _ _ => Nat.one_lt_two_pow (by omega),encN_mul',encN_sub',
    encN_and L _ _ hu (fun _ _ => by omega),encN_xor]
  · exact encN_congr fun l hl => nabs_digit (hd l hl)
  · exact fun l hl => lt_of_le_of_lt Nat.and_le_left (hu l hl)
  · exact fun l _ => by omega
  · intro l _
    calc
      _ ≤ 1*(2^κ-1) := Nat.mul_le_mul_right _ (h1 _)
      _ = _ := one_mul _

/-- A biased number as natural digits. -/
theorem bias_eq {k L : ℕ} {f : ℕ → ℤ} (hf : ∀ l < L, |f l| < 2^k) :
    ((encN (k+1) L (fun _ => 2^k):ℕ):ℤ) + enc (k+1) L f = ((encN (k+1) L (fun l => (f l+2^k).toNat):ℕ):ℤ) := by
  rw [enc_cast,enc_cast,enc_add]
  refine enc_congr fun l hl => ?_
  have := (abs_lt.mp (hf l hl)).1
  rw [Int.toNat_of_nonneg (by linarith)]
  push_cast
  ring
theorem norm1_digit {L : ℕ} {f : ℕ → ℤ} {l : ℕ} (hl : l < L) : |f l| ≤ norm1 L f :=
  single_le_sum (f:=fun s => |f s|) (fun _ _ => abs_nonneg _) (mem_range.mpr hl)
/-- Digit sum of a masked number. -/
theorem mask_sum {K L : ℕ} {u : ℕ → ℕ} {p : ℕ → Prop} [DecidablePred p] (hu : ∀ l < L, u l < 2^K)
    (hs : ∑ l ∈ range L, u l < 2^K-1) :
    (encN K L u &&& encN K L (fun l => if p l then 2^K-1 else 0)) % (2^K-1) = ∑ l ∈ range L, if p l then u l else 0 := by
  have hp : 0 < 2^K := by positivity
  rw [encN_and L _ _ hu (fun l _ => by split_ifs <;> omega),digit_sum]
  have h₁ : ∀ l ∈ range L, (u l &&& if p l then 2^K-1 else 0) = if p l then u l else 0 := fun l hl => by
    split_ifs
    · rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (hu l (mem_range.mp hl))]
    · rw [Nat.and_zero]
  rw [sum_congr rfl h₁]
  refine Nat.mod_eq_of_lt (lt_of_le_of_lt (sum_le_sum fun l _ => ?_) hs)
  split_ifs <;> omega

/-- `encN` by recursion, for the kernel. -/
def encE (K : ℕ) (u : ℕ → ℕ) (L : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun n ih => Nat.add ih (Nat.shiftLeft (u n) (Nat.mul K n))) L
theorem encE_eq (K L : ℕ) (u : ℕ → ℕ) : encE K u L = encN K L u := by
  induction L with
  | zero => simp [encE,encN]
  | succ L ih =>
    show encE K u L + (u L) <<< (K*L) = _
    rw [ih,Nat.shiftLeft_eq]
    unfold encN
    rw [sum_range_succ,pow_mul]
end W22
