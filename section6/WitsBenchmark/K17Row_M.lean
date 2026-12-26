/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.K17Step

@[expose] public section

/-! ### K17Row -/
section
/-! Reduced E.17: scans of the rows of a book, a whole chunk at once. A chunk holds 60 rows of 12 fields of 36 bits
(lower and upper ends alternate); the other fields serve as guard bits. -/
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Red
open Col (seqN seqZ seqN_eq seqZ_eq zm za zd zle zm_eq za_eq)
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000

/-! ### Vectors of 72-bit digits -/
def V : (ℕ → ℕ) → ℕ → ℕ
  | _,0 => 0
  | a,K+1 => a 0+4722366482869645213696*V (fun i => a (i+1)) K
theorem split_land {x₀ y₀ : ℕ} (x y : ℕ) (hx : x₀ < 4722366482869645213696) (hy : y₀ < 4722366482869645213696) :
    Nat.land (x₀+4722366482869645213696*x) (y₀+4722366482869645213696*y) =
      Nat.land x₀ y₀+4722366482869645213696*Nat.land x y := by
  have e : (4722366482869645213696:ℕ) = 2^72 := by norm_num
  rw [e] at *
  have hz : Nat.land x₀ y₀ < 2^72 := Nat.and_lt_two_pow _ hy
  apply Nat.eq_of_testBit_eq
  intro j
  change ((x₀+2^72*x) &&& (y₀+2^72*y)).testBit j = _
  rw [Nat.testBit_and,add_comm x₀,add_comm y₀,add_comm (Nat.land x₀ y₀),Nat.testBit_two_pow_mul_add _ hx,
    Nat.testBit_two_pow_mul_add _ hy,Nat.testBit_two_pow_mul_add _ hz]
  split_ifs
  · exact (Nat.testBit_and _ _ _).symm
  exact (Nat.testBit_and _ _ _).symm
theorem split_lor {x₀ y₀ : ℕ} (x y : ℕ) (hx : x₀ < 4722366482869645213696) (hy : y₀ < 4722366482869645213696) :
    Nat.lor (x₀+4722366482869645213696*x) (y₀+4722366482869645213696*y) =
      Nat.lor x₀ y₀+4722366482869645213696*Nat.lor x y := by
  have e : (4722366482869645213696:ℕ) = 2^72 := by norm_num
  rw [e] at *
  have hz : Nat.lor x₀ y₀ < 2^72 := Nat.or_lt_two_pow hx hy
  apply Nat.eq_of_testBit_eq
  intro j
  change ((x₀+2^72*x) ||| (y₀+2^72*y)).testBit j = _
  rw [Nat.testBit_or,add_comm x₀,add_comm y₀,add_comm (Nat.lor x₀ y₀),Nat.testBit_two_pow_mul_add _ hx,
    Nat.testBit_two_pow_mul_add _ hy,Nat.testBit_two_pow_mul_add _ hz]
  split_ifs
  · exact (Nat.testBit_or _ _ _).symm
  exact (Nat.testBit_or _ _ _).symm
def cst (c : ℕ) : ℕ → ℕ := fun _ => c
theorem V_le {a b : ℕ → ℕ} : ∀ {K : ℕ}, (∀ i, a i ≤ b i) → V a K ≤ V b K
  | 0,_ => le_rfl
  | K+1,h => Nat.add_le_add (h 0) (Nat.mul_le_mul_left _ (V_le fun i => h (i+1)))
theorem bit36 {x : ℕ} (h : Nat.land x 68719476736 = 68719476736) : 68719476736 ≤ x := by
  by_contra hh
  have e : x &&& 2^36 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and,Nat.testBit_two_pow,Nat.zero_testBit]
    by_cases hj : 36 = j
    · subst hj
      rw [Nat.testBit_lt_two_pow (by norm_num;omega)]
      rfl
    simp [hj]
  have h' : x &&& 2^36 = 2^36 := h
  rw [e] at h'
  norm_num at h'
/-- Two guarded differences with the same subtrahend. -/
theorem guard : ∀ {K : ℕ} {a b l : ℕ → ℕ}, (∀ i, a i < 68719476736) → (∀ i, b i < 68719476736) → (∀ i, l i ≤ 68719476736) →
    Nat.land (Nat.lor (V a K+V (cst 68719476736) K-V l K) (V b K+V (cst 68719476736) K-V l K)) (V (cst 68719476736) K) =
      V (cst 68719476736) K → ∀ i < K, l i ≤ a i ∨ l i ≤ b i
  | 0,_,_,_,_,_,_,_,i,hi => absurd hi (Nat.not_lt_zero _)
  | K+1,a,b,l,ha,hb,hl,h,i,hi => by
    have m : V (fun i => l (i+1)) K ≤ V (cst 68719476736) K := V_le fun i => hl (i+1)
    have a₀ := ha 0
    have b₀ := hb 0
    have l₀ := hl 0
    have e (c : ℕ → ℕ) : V c (K+1)+V (cst 68719476736) (K+1)-V l (K+1) = (c 0+68719476736-l 0)+
        4722366482869645213696*(V (fun i => c (i+1)) K+V (cst 68719476736) K-V (fun i => l (i+1)) K) := by
      change c 0+4722366482869645213696*V (fun i => c (i+1)) K+(68719476736+4722366482869645213696*V (cst 68719476736) K)-
        (l 0+4722366482869645213696*V (fun i => l (i+1)) K) = _
      omega
    rw [e a,e b,split_lor _ _ (by omega) (by omega)] at h
    have q : V (cst 68719476736) (K+1) = 68719476736+4722366482869645213696*V (cst 68719476736) K := rfl
    have r : Nat.lor (a 0+68719476736-l 0) (b 0+68719476736-l 0) < 4722366482869645213696 := by
      have := Nat.or_lt_two_pow (x:=a 0+68719476736-l 0) (y:=b 0+68719476736-l 0) (n:=72) (by norm_num;omega) (by norm_num;omega)
      norm_num at this
      exact this
    rw [q,split_land _ _ r (by norm_num)] at h
    have s : Nat.land (Nat.lor (a 0+68719476736-l 0) (b 0+68719476736-l 0)) 68719476736 ≤ 68719476736 := Nat.and_le_right
    have h₁ : Nat.land (Nat.lor (a 0+68719476736-l 0) (b 0+68719476736-l 0)) 68719476736 = 68719476736 := by omega
    have h₂ : Nat.land (Nat.lor (V (fun i => a (i+1)) K+V (cst 68719476736) K-V (fun i => l (i+1)) K)
        (V (fun i => b (i+1)) K+V (cst 68719476736) K-V (fun i => l (i+1)) K)) (V (cst 68719476736) K) = V (cst 68719476736) K := by omega
    cases i with
    | zero =>
      by_contra hh
      push_neg at hh
      have := bit36 h₁
      have r' := Nat.or_lt_two_pow (x:=a 0+68719476736-l 0) (y:=b 0+68719476736-l 0) (n:=36) (by norm_num;omega) (by norm_num;omega)
      have r'' : Nat.lor (a 0+68719476736-l 0) (b 0+68719476736-l 0) < 68719476736 := by norm_num at r';exact r'
      omega
    | succ i => exact guard (fun i => ha (i+1)) (fun i => hb (i+1)) (fun i => hl (i+1)) h₂ i (by omega)
/-- The fields of a number under the mask. -/
def fd (X i : ℕ) : ℕ := X/2^(72*i)%68719476736
theorem fd_lt (X i : ℕ) : fd X i < 68719476736 := Nat.mod_lt _ (by norm_num)
theorem mask : ∀ (K X : ℕ), Nat.land X (V (cst 68719476735) K) = V (fd X) K
  | 0,X => Nat.and_zero X
  | K+1,X => by
    have e := Nat.mod_add_div X 4722366482869645213696
    have q : V (cst 68719476735) (K+1) = 68719476735+4722366482869645213696*V (cst 68719476735) K := rfl
    conv_lhs => rw [q,←e]
    rw [split_land _ _ (Nat.mod_lt _ (by norm_num)) (by norm_num),mask K]
    have h₀ : Nat.land (X%4722366482869645213696) 68719476735 = fd X 0 := by
      have := Nat.and_two_pow_sub_one_eq_mod (X%4722366482869645213696) 36
      have h' : Nat.land (X%4722366482869645213696) 68719476735 = X%4722366482869645213696%68719476736 := this
      rw [h',Nat.mod_mod_of_dvd _ (by norm_num)]
      simp [fd]
    have h₁ : fd (X/4722366482869645213696) = fun i => fd X (i+1) := by
      funext i
      unfold fd
      rw [Nat.div_div_eq_div_mul,show 4722366482869645213696*2^(72*i) = 2^(72*(i+1)) by rw [Nat.mul_succ,pow_add];norm_num [mul_comm]]
    rw [h₀,h₁]
    rfl
/-! ### Repeated vectors -/
def rep (w n : ℕ) : ℕ := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul w n)) 1) (Nat.sub (Nat.pow 2 w) 1)
theorem rep_zero (w : ℕ) : rep w 0 = 0 := by
  change (2^(w*0)-1)/(2^w-1) = 0
  simp
theorem rep_succ {w : ℕ} (hw : 0 < w) (n : ℕ) : rep w (n+1) = 1+2^w*rep w n := by
  have h₂ : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
  have key : ∀ n, ∃ q, 2^(w*n) = q*(2^w-1)+1 ∧ rep w n = q := by
    intro n
    induction n with
    | zero => exact ⟨0,by simp,rep_zero w⟩
    | succ n ih =>
      obtain ⟨q,h,_⟩ := ih
      have e : 2^(w*(n+1)) = (1+2^w*q)*(2^w-1)+1 := by
        obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_lt h₂
        rw [Nat.mul_succ,pow_add,h]
        have : 2^w-1 = m+1 := by omega
        rw [this,show 2^w = m+2 by omega]
        ring
      refine ⟨_,e,?_⟩
      change (2^(w*(n+1))-1)/(2^w-1) = _
      rw [e,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega)]
  obtain ⟨q,h,e⟩ := key n
  obtain ⟨q',h',e'⟩ := key (n+1)
  rw [e,e']
  have : q'*(2^w-1) = (1+2^w*q)*(2^w-1) := by
    have h'' : 2^(w*(n+1)) = (1+2^w*q)*(2^w-1)+1 := by
      obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_lt h₂
      rw [Nat.mul_succ,pow_add,h]
      have : 2^w-1 = m+1 := by omega
      rw [this,show 2^w = m+2 by omega]
      ring
    omega
  exact Nat.eq_of_mul_eq_mul_right (by omega) this
theorem V_cst (c : ℕ) : ∀ K, V (cst c) K = Nat.mul c (rep 72 K)
  | 0 => by rw [rep_zero];rfl
  | K+1 => by
    change c+4722366482869645213696*V (cst c) K = c*rep 72 (K+1)
    rw [V_cst c K,rep_succ (by norm_num)]
    change c+4722366482869645213696*(c*rep 72 K) = _
    norm_num
    ring
/-- Six digits, repeated `n` times. -/
def six (l : ℕ → ℕ) : ℕ := V l 6
theorem V_rep {l : ℕ → ℕ} (h : ∀ i, l (i+6) = l i) : ∀ n, V l (6*n) = Nat.mul (six l) (rep 432 n)
  | 0 => by rw [rep_zero];rfl
  | n+1 => by
    have e : (fun i => l (i+6)) = l := funext h
    have ih := V_rep h n
    have q : V l (6*(n+1)) = l 0+4722366482869645213696*(l 1+4722366482869645213696*(l 2+4722366482869645213696*(l 3+
      4722366482869645213696*(l 4+4722366482869645213696*(l 5+4722366482869645213696*V (fun i => l (i+6)) (6*n)))))) := rfl
    have q' : six l = l 0+4722366482869645213696*(l 1+4722366482869645213696*(l 2+4722366482869645213696*(l 3+
      4722366482869645213696*(l 4+4722366482869645213696*(l 5+4722366482869645213696*0))))) := rfl
    have r : Nat.mul (six l) (rep 432 (n+1)) = six l+2^432*Nat.mul (six l) (rep 432 n) := by
      rw [rep_succ (by norm_num)]
      change six l*(1+2^432*rep 432 n) = six l+2^432*(six l*rep 432 n)
      ring
    rw [q,e,ih,r,q']
    generalize Nat.mul _ (rep 432 n) = S
    norm_num
    omega

/-! ### The test of a run of rows -/
def msk (K : ℕ) : ℕ := Nat.mul 68719476735 (rep 72 K)
def grd (K : ℕ) : ℕ := Nat.mul 68719476736 (rep 72 K)
/-- `l i ≤ a i` or `l i ≤ b i` for the digits of the three numbers. -/
def geT (A B L g : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.lor (Nat.sub (Nat.add A g) L) (Nat.sub (Nat.add B g) L)) g) g
theorem geT_ok {K : ℕ} {a b l : ℕ → ℕ} (ha : ∀ i, a i < 68719476736) (hb : ∀ i, b i < 68719476736) (hl : ∀ i, l i ≤ 68719476736)
    (h : geT (V a K) (V b K) (V l K) (grd K) = true) : ∀ i < K, l i ≤ a i ∨ l i ≤ b i := by
  have e : grd K = V (cst 68719476736) K := (V_cst _ _).symm
  rw [e] at h
  exact guard ha hb hl (Nat.eq_of_beq_eq_true h)
theorem msk_eq (X K : ℕ) : Nat.land X (msk K) = V (fd X) K := by
  rw [←mask,V_cst]
  rfl
/-- Digits of the shifted chunk. -/
theorem fd_field (c r₀ r j : ℕ) (hj : j < 6) : fd (Nat.shiftRight c (Nat.mul 432 r₀)) (6*r+j) = slot 36 (slot 432 c (r₀+r)) (2*j) ∧
    fd (Nat.shiftRight (Nat.shiftRight c (Nat.mul 432 r₀)) 36) (6*r+j) = slot 36 (slot 432 c (r₀+r)) (2*j+1) := by
  have s₁ : ∀ a b : ℕ, Nat.shiftRight a b = a/2^b := fun a b => Nat.shiftRight_eq_div_pow a b
  have key : ∀ (k e : ℕ), e+36 ≤ 432 → c/2^(432*(r₀+r)+e)%68719476736 = c/2^(432*(r₀+r))%2^432/2^e%2^36 := by
    intro k e he
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show (68719476736:ℕ) = 2^36 by norm_num,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,
      Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
    by_cases hi : i < 36
    · have : i+e < 432 := by omega
      simp only [hi,this,decide_true,Bool.true_and]
      congr 1
      omega
    simp [hi]
  unfold fd slot
  rw [s₁,s₁,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,
    Nat.div_div_eq_div_mul,←pow_add,←pow_add,←pow_add]
  constructor
  · rw [show Nat.mul 432 r₀+72*(6*r+j) = 432*(r₀+r)+36*(2*j) by change 432*r₀+_ = _;ring]
    exact key 0 _ (by omega)
  rw [show Nat.mul 432 r₀+(36+72*(6*r+j)) = 432*(r₀+r)+36*(2*j+1) by change 432*r₀+_ = _;ring]
  exact key 0 _ (by omega)

/-! ### A run of rows of one chunk against one box -/
def geS (A L g : ℕ) : Bool := Nat.beq (Nat.land (Nat.sub (Nat.add A g) L) g) g
theorem geS_eq (A L g : ℕ) : geS A L g = geT A A L g := by
  unfold geS geT
  rw [show ∀ x, Nat.lor x x = x from Nat.or_self]
def p6 (a b c d e f : ℕ) : ℕ := Nat.add a (Nat.mul 4722366482869645213696 (Nat.add b (Nat.mul 4722366482869645213696 (Nat.add c
  (Nat.mul 4722366482869645213696 (Nat.add d (Nat.mul 4722366482869645213696 (Nat.add e (Nat.mul 4722366482869645213696 f)))))))))
def per (a b c d e f : ℕ) (i : ℕ) : ℕ := match i%6 with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f
theorem per_six (a b c d e f : ℕ) : six (per a b c d e f) = p6 a b c d e f := by
  change a+4722366482869645213696*(b+4722366482869645213696*(c+4722366482869645213696*(d+4722366482869645213696*(e+
    4722366482869645213696*(f+4722366482869645213696*0))))) = _
  rfl
theorem per_add (a b c d e f i : ℕ) : per a b c d e f (i+6) = per a b c d e f i := by unfold per;rw [Nat.add_mod_right]
theorem per_le {a b c d e f m : ℕ} (h : a ≤ m ∧ b ≤ m ∧ c ≤ m ∧ d ≤ m ∧ e ≤ m ∧ f ≤ m) (i : ℕ) : per a b c d e f i ≤ m := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  unfold per
  split <;> assumption
def bz (z : ℤ) : ℕ := nt (za z 34359738368)
def inR (z : ℤ) : Bool := cond (zle (-34359738368) z) (zle z 34359738367) false
def inRI (a : IS) : Bool := cond (inR a.lo) (inR a.hi) false
def okB (W : IB) : Bool := cond (inRI W.gap) (cond (inRI W.off) (cond (inRI W.dl) (cond (inRI W.dr) (cond (inRI W.left) (inRI W.right) false) false) false) false) false
def pkL (W : IB) : ℕ := p6 (bz W.gap.lo) (bz W.off.lo) (bz W.dl.lo) (bz W.dr.lo) (bz W.left.lo) (bz W.right.lo)
def pkH (W : IB) : ℕ := p6 (bz W.gap.hi) (bz W.off.hi) (bz W.dl.hi) (bz W.dr.hi) (bz W.left.hi) (bz W.right.hi)
theorem inR_ok {z : ℤ} (h : inR z = true) : ((bz z:ℕ):ℤ) = z+34359738368 ∧ bz z < 68719476736 := by
  unfold inR at h
  rw [cond_iff,zle_iff,zle_iff] at h
  have e : ((bz z:ℕ):ℤ) = z+34359738368 := by
    unfold bz
    rw [za_eq]
    exact nt_eq (by omega)
  exact ⟨e,by omega⟩
def chunkT (c r n pl ph : ℕ) : Bool := seqN (Nat.mul 6 n) fun K => seqN (msk K) fun M => seqN (grd K) fun g => seqN (rep 432 n) fun R =>
  seqN (Nat.shiftRight c (Nat.mul 432 r)) fun X => cond (geS (Nat.land X M) (Nat.mul pl R) g)
    (geS (Nat.mul ph R) (Nat.land (Nat.shiftRight X 36) M) g) false
theorem field_eq (v i : ℕ) : field v i = (slot 36 v i:ℤ)-34359738368 := Int.subNatNat_eq_coe
theorem slot_lt (v i : ℕ) : slot 36 v i < 68719476736 := Nat.mod_lt _ (by norm_num)
theorem chunkT_ok {c r n : ℕ} {W : IB} (hW : okB W = true) (h : chunkT c r n (pkL W) (pkH W) = true) {i : ℕ} (hi : i < n) :
    (rowOf (slot 432 c (r+i))).sub W = true := by
  unfold okB inRI at hW
  simp only [cond_iff] at hW
  obtain ⟨⟨a₁,a₂⟩,⟨a₃,a₄⟩,⟨a₅,a₆⟩,⟨a₇,a₈⟩,⟨b₁,b₂⟩,b₃,b₄⟩ := hW
  replace a₁ := inR_ok a₁
  replace a₂ := inR_ok a₂
  replace a₃ := inR_ok a₃
  replace a₄ := inR_ok a₄
  replace a₅ := inR_ok a₅
  replace a₆ := inR_ok a₆
  replace a₇ := inR_ok a₇
  replace a₈ := inR_ok a₈
  replace b₁ := inR_ok b₁
  replace b₂ := inR_ok b₂
  replace b₃ := inR_ok b₃
  replace b₄ := inR_ok b₄
  unfold chunkT at h
  simp only [seqN_eq,cond_iff,geS_eq] at h
  obtain ⟨h₁,h₂⟩ := h
  have K₀ : ∀ j < 6, 6*i+j < 6*n := by intro j hj;omega
  unfold pkL at h₁
  unfold pkH at h₂
  rw [msk_eq,←per_six,←V_rep (per_add _ _ _ _ _ _)] at h₁ h₂
  have g₁ := geT_ok (fd_lt _) (fd_lt _) (per_le ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩) h₁
  have g₂ := geT_ok (fun i => Nat.lt_succ_of_le (per_le (m:=68719476735) ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩ i))
    (fun i => Nat.lt_succ_of_le (per_le (m:=68719476735) ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩ i)) (fun i => (fd_lt _ i).le) h₂
  have p (a b c d e f j : ℕ) (hj : j < 6) : per a b c d e f (6*i+j) = per a b c d e f j := by
    unfold per;rw [Nat.mul_add_mod]
  have l (j : ℕ) (hj : j < 6) := g₁ _ (K₀ j hj)
  have u (j : ℕ) (hj : j < 6) := g₂ _ (K₀ j hj)
  simp only [or_self] at l u
  have l' (j : ℕ) (hj : j < 6) := (p _ _ _ _ _ _ j hj) ▸ (fd_field c r i j hj).1 ▸ l j hj
  have u' (j : ℕ) (hj : j < 6) := (p _ _ _ _ _ _ j hj) ▸ (fd_field c r i j hj).2 ▸ u j hj
  have l₀ : bz W.gap.lo ≤ slot 36 (slot 432 c (r+i)) 0 := l' 0 (by norm_num)
  have l₁ : bz W.off.lo ≤ slot 36 (slot 432 c (r+i)) 2 := l' 1 (by norm_num)
  have l₂ : bz W.dl.lo ≤ slot 36 (slot 432 c (r+i)) 4 := l' 2 (by norm_num)
  have l₃ : bz W.dr.lo ≤ slot 36 (slot 432 c (r+i)) 6 := l' 3 (by norm_num)
  have l₄ : bz W.left.lo ≤ slot 36 (slot 432 c (r+i)) 8 := l' 4 (by norm_num)
  have l₅ : bz W.right.lo ≤ slot 36 (slot 432 c (r+i)) 10 := l' 5 (by norm_num)
  have u₀ : slot 36 (slot 432 c (r+i)) 1 ≤ bz W.gap.hi := u' 0 (by norm_num)
  have u₁ : slot 36 (slot 432 c (r+i)) 3 ≤ bz W.off.hi := u' 1 (by norm_num)
  have u₂ : slot 36 (slot 432 c (r+i)) 5 ≤ bz W.dl.hi := u' 2 (by norm_num)
  have u₃ : slot 36 (slot 432 c (r+i)) 7 ≤ bz W.dr.hi := u' 3 (by norm_num)
  have u₄ : slot 36 (slot 432 c (r+i)) 9 ≤ bz W.left.hi := u' 4 (by norm_num)
  have u₅ : slot 36 (slot 432 c (r+i)) 11 ≤ bz W.right.hi := u' 5 (by norm_num)
  generalize slot 432 c (r+i) = v at *
  unfold IB.sub IS.sub rowOf
  simp only [Bool.and_eq_true,decide_eq_true_eq,field_eq]
  omega

/-! ### Scans of a book -/
def getF (t : Tree) (i : ℕ) : ℕ := Tree.rec (motive := fun _ => ℕ → ℕ) (fun v _ => v) (fun m _ _ f h i => cond (Nat.blt i m) (f i) (h i)) t i
theorem getF_eq (t : Tree) (i : ℕ) : getF t i = t.get i := by
  induction t with
  | leaf => rfl
  | node m a b ha hb =>
    change cond (Nat.blt i m) (getF a i) (getF b i) = cond (Nat.blt i m) (a.get i) (b.get i)
    rw [ha,hb]
def readF (t : Tree) (W : IB) (pl ph : ℕ) (f : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ n => Nat.beq n 0) (fun _ ih i n => cond (Nat.beq n 0) true
    (seqN (Nat.div i 60) fun q => seqN (Nat.mod i 60) fun r => seqN (Nat.sub 60 r) fun s => seqN (cond (Nat.ble n s) n s) fun k =>
      seqN (getF t q) fun c => cond (cond (chunkT c r k pl ph) true (scan (fun j => (rowOf (slot 432 c j)).done W) k r))
        (seqN (Nat.add i k) fun i => seqN (Nat.sub n k) fun n => ih i n) false)) f
theorem readF_ok {t : Tree} {W : IB} (hW : okB W = true) : ∀ {f i n : ℕ}, readF t W (pkL W) (pkH W) f i n = true →
    ∀ j, i ≤ j → j < i+n → (bookOf t j).done W = true
  | 0,i,n,h,j,h₁,h₂ => by
    have : n = 0 := Nat.eq_of_beq_eq_true h
    omega
  | f+1,i,n,h,j,h₁,h₂ => by
    change cond (Nat.beq n 0) true (seqN (Nat.div i 60) fun q => seqN (Nat.mod i 60) fun r => seqN (Nat.sub 60 r) fun s =>
      seqN (cond (Nat.ble n s) n s) fun k => seqN (getF t q) fun c =>
        cond (cond (chunkT c r k (pkL W) (pkH W)) true (scan (fun j => (rowOf (slot 432 c j)).done W) k r))
        (seqN (Nat.add i k) fun i => seqN (Nat.sub n k) fun n => readF t W (pkL W) (pkH W) f i n) false) = true at h
    cases hn : Nat.beq n 0 with
    | true =>
      have : n = 0 := Nat.eq_of_beq_eq_true hn
      omega
    | false =>
      rw [hn] at h
      simp only [seqN_eq,Bool.cond_false,cond_iff,getF_eq] at h
      obtain ⟨h₃,h₄⟩ := h
      have hk : (cond (Nat.ble n (Nat.sub 60 (Nat.mod i 60))) n (Nat.sub 60 (Nat.mod i 60))) ≤ 60-i%60 ∧
          (cond (Nat.ble n (Nat.sub 60 (Nat.mod i 60))) n (Nat.sub 60 (Nat.mod i 60))) ≤ n := by
        cases hh : Nat.ble n (Nat.sub 60 (Nat.mod i 60))
        · have : ¬ n ≤ 60-i%60 := fun h' => by
            have := Nat.ble_eq_true_of_le h'
            rw [show Nat.ble n (60-i%60) = Nat.ble n (Nat.sub 60 (Nat.mod i 60)) from rfl,hh] at this
            exact Bool.noConfusion this
          exact ⟨le_rfl,by change 60-i%60 ≤ n;omega⟩
        exact ⟨Nat.le_of_ble_eq_true hh,le_rfl⟩
      generalize cond (Nat.ble n (Nat.sub 60 (Nat.mod i 60))) n (Nat.sub 60 (Nat.mod i 60)) = k at *
      rcases lt_or_ge j (i+k) with hj|hj
      · have e₁ : j/60 = i/60 := by omega
        have e₂ : j%60 = i%60+(j-i) := by omega
        unfold bookOf
        rw [e₁,e₂]
        cases hc : chunkT (t.get (Nat.div i 60)) (Nat.mod i 60) k (pkL W) (pkH W)
        · rw [hc] at h₃
          exact scan_ok h₃ (i%60+(j-i)) (by change i%60 ≤ _;omega) (by change _ < i%60+k;omega)
        have := chunkT_ok hW hc (i:=j-i) (by omega)
        unfold IB.done
        rw [show (rowOf (slot 432 (t.get (i/60)) (i%60+(j-i)))).sub W = true from this,Bool.or_true]
      exact readF_ok hW h₄ j hj (by change j < i+k+(n-k);omega)
theorem scan_of {f : ℕ → Bool} : ∀ {n i : ℕ}, (∀ r, i ≤ r → r < i+n → f r = true) → scan f n i = true
  | 0,_,_ => rfl
  | n+1,i,h => by
    unfold scan
    rw [h i le_rfl (by omega),scan_of fun r h₁ h₂ => h r (by omega) (by omega)]
    rfl
/-- The new form of `reads (fun i => (bookOf t i).done W) lo hi`. -/
def readsN (t : Tree) (W : IB) (lo hi : ℤ) : Bool := cond (okB W) (seqN (pkL W) fun pl => seqN (pkH W) fun ph =>
  seqN (rowLo lo) fun i => seqN (Nat.sub (rowHi hi) i) fun n => readF t W pl ph 60 i n) false
theorem readsN_ok {t : Tree} {W : IB} {lo hi : ℤ} (h : readsN t W lo hi = true) : reads (fun i => (bookOf t i).done W) lo hi = true := by
  unfold readsN at h
  rw [cond_iff] at h
  simp only [seqN_eq] at h
  exact scan_of (readF_ok h.1 h.2)
theorem done_flip (Z W : IB) : Z.flip.done W = Z.done W.flip := by
  -- 4.36: `decide_eq_true_eq` does not fire when the Decidable instance still holds the unreduced record
  have hl : ∀ a : IS, a.live = false ↔ ¬ a.lo ≤ a.hi := fun _ => decide_eq_false_iff_not
  have hs : ∀ a b : IS, a.sub b = true ↔ b.lo ≤ a.lo ∧ a.hi ≤ b.hi := fun a b => by simp only [IS.sub,Bool.and_eq_true,decide_eq_true_eq]
  rw [Bool.eq_iff_iff]
  simp only [IB.done,IB.live,IB.sub,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff,Bool.and_eq_true,hl,hs,IB.flip]
  omega
def backN (t : Tree) (lo hi : ℤ) (W : IB) : Bool := cond (readsN t W lo hi) (readsN t W.flip (zneg hi) (zneg lo)) false
def frontN (t : Tree) (lo hi : ℤ) (W : IB) : Bool := cond (readsN t W lo hi)
  (cond (zle hi 72351744000) true (cond (zle W.dl.lo 4299161600) (zle 12603883520 W.dl.hi) false)) false
theorem backN_ok {t : Tree} {lo hi : ℤ} {W : IB} (h : backN t lo hi W = true) : backTest (bookOf t) lo hi W = true := by
  unfold backN at h
  rw [cond_iff,zneg_eq,zneg_eq] at h
  unfold backTest
  simp only [done_flip]
  rw [readsN_ok h.1,readsN_ok h.2]
  rfl
theorem frontN_ok {t : Tree} {lo hi : ℤ} {W : IB} (h : frontN t lo hi W = true) : frontTest (bookOf t) lo hi W = true := by
  unfold frontN at h
  rw [cond_iff] at h
  unfold frontTest
  rw [readsN_ok h.1,Bool.true_and,decide_eq_true_eq]
  cases hh : zle hi 72351744000 with
  | true => exact .inl (zle_iff.mp hh)
  | false =>
    have h₂ := h.2
    rw [hh] at h₂
    simp only [Bool.cond_false,cond_iff,zle_iff] at h₂
    exact .inr h₂
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Red
end
end

/-! ### K17Run_T -/
section
/-! Reduced E.17: the plan of a group read directly from its words, and the soundness of the whole group. -/
open MeasureTheory
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Red
open Col (seqN seqZ seqN_eq seqZ_eq zm za zd zle zm_eq za_eq BT claim colV)
open Risk (RT valHi valLo leafHi leafLo dHi dLo vz)
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {r : RTabs} {f : FC} {T : BT} {cnt : ℕ} {Z : IB} {H L : ℕ → RT}

/-! ### Risk rows -/
def row (t : RT) (K : ℕ) : RT := RT.rec (motive := fun _ => ℕ → RT) (fun _ => .nil) (fun s m N _ => .leaf s m N)
  (fun p _ _ f h k => cond (Nat.ble p k) (h k) (f k)) t K
theorem row_at (g : ℕ → ℕ → ℕ → ℕ → ℕ) (t : RT) (K i : ℕ) : t.at g K i = (row t K).at g K i := by
  induction t with
  | nil => rfl
  | leaf => rfl
  | node p a b ha hb =>
    change (cond (Nat.ble p K) (b.at g K i) (a.at g K i)) = RT.at g (cond (Nat.ble p K) (row b K) (row a K)) K i
    cases Nat.ble p K
    · exact ha
    exact hb
def hiN (t : RT) (K i : ℕ) : ℕ := cond (Nat.ble 320 K) 281474976710656 (seqN ((row t K).at leafHi K i) dHi)
def loZ (t : RT) (K i : ℕ) : ℤ := cond (Nat.ble 320 K) (-4503599627370496) (seqN ((row t K).at leafLo K i) dLo)
theorem hiN_eq (t : RT) {K i : ℕ} {k : ℤ} (h : Int.toNat (k+160) = K) : valHi t i k = ((hiN t K i:ℕ):ℤ) := by
  unfold valHi hiN
  rw [h,seqN_eq,←row_at]
  cases Nat.ble 320 K <;> rfl
theorem loZ_eq (t : RT) {K i : ℕ} {k : ℤ} (h : Int.toNat (k+160) = K) : valLo t i k = loZ t K i := by
  unfold valLo loZ
  rw [h,seqN_eq,←row_at]
  rfl
def chU (w a b : ℕ) : ℕ := Nat.div (Nat.add (Nat.add (Nat.mul (Nat.sub 512 w) a) (Nat.mul w b)) 511) 512
def chD (w : ℕ) (a b : ℤ) : ℤ := fl (za (zm (Int.ofNat (Nat.sub 512 w)) a) (zm (Int.ofNat w) b)) 512
theorem chU_eq {w : ℕ} (hw : w ≤ 512) (a b : ℕ) : chordUp w a b = ((chU w a b:ℕ):ℤ) := by
  refine nc_cup (d:=512) (by norm_num) ?_ rfl
  unfold mix
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq]
  push_cast [Nat.cast_sub hw]
  rfl
theorem chD_eq {w : ℕ} (hw : w ≤ 512) (a b : ℤ) : chordDn w a b = chD w a b := by
  unfold chordDn chD mix
  rw [fl_eq _ (by norm_num),za_eq,zm_eq,zm_eq]
  simp only [Nat.sub_eq,Int.ofNat_eq_coe]
  rw [Nat.cast_sub hw]
  rfl
/-- Risk tables from the trees of the two sides. -/
def risks (H L : ℕ → RT) : RTabs := ⟨fun c => (vz c:ℤ),fun c => valHi (H c),fun c => valLo (L c)⟩
def dvF (g h : ℕ) (s : ℤ) : ℤ := fl (zm s 26214400000) (cond (zle 0 s) h g)
def dvC (g h : ℕ) (s : ℤ) : ℤ := ce (zm s 26214400000) (cond (zle 0 s) g h)
theorem dvF_eq {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (s : ℤ) : divLo ⟨g,h⟩ s = dvF g h s := by
  unfold divLo dvF
  rw [zm_eq,fl_eq _ (by cases zle 0 s <;> assumption)]
  cases h' : zle 0 s
  · rw [if_neg (fun hh => by rw [zle_iff.mpr hh] at h';exact Bool.noConfusion h')];rfl
  rw [if_pos (zle_iff.mp h')];rfl
theorem dvC_eq {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (s : ℤ) : divHi ⟨g,h⟩ s = dvC g h s := by
  unfold divHi dvC
  rw [zm_eq,ce_eq _ (by cases zle 0 s <;> assumption)]
  cases h' : zle 0 s
  · rw [if_neg (fun hh => by rw [zle_iff.mpr hh] at h';exact Bool.noConfusion h')];rfl
  rw [if_pos (zle_iff.mp h')];rfl
def gu (h : ℕ) : ℕ := Nat.div (Nat.add h 20971519) 20971520
def gd (g : ℕ) : ℕ := Nat.div g 20971520
/-- The two ends of the tie. -/
def tieA (f : FC) (T₁ T₂ : RT) (l l' : ℤ) (g h dn dw : ℕ) : ℤ :=
  zs (za (zs (za (mx 0 (seqN (gu h) fun i => seqN (Nat.add dn 140) fun K => chD dw (loZ T₂ K i) (loZ T₂ (Nat.succ K) i))) f.m.east.lo)
    (mn 629145600 (za (za f.m.west.hi (Int.ofNat (seqN (gd g) fun i => seqN (Nat.sub 179 dn) fun K =>
      chU (Nat.sub 512 dw) (hiN T₁ K i) (hiN T₁ (Nat.succ K) i)))) 247464))) (crLoR f.k.c.lo l)) (crHiR (zneg f.k.c.lo) f.k.S₀ l' f.crR)
def tieB (f : FC) (T₁ T₂ : RT) (l l' : ℤ) (g h un uw : ℕ) : ℤ :=
  zs (za (zs (mn 629145600 (za (za (Int.ofNat (seqN (gd g) fun i => seqN (Nat.add un 140) fun K => chU uw (hiN T₁ K i) (hiN T₁ (Nat.succ K) i))) f.m.east.hi) 247464))
    (za f.m.west.lo (mx 0 (seqN (gu h) fun i => seqN (Nat.sub 179 un) fun K => chD (Nat.sub 512 uw) (loZ T₂ K i) (loZ T₂ (Nat.succ K) i))))) (crHiR f.k.c.hi f.k.U₀ l f.crL)) (crLoR (zneg f.k.c.hi) l')
theorem gdn_nat (g : ℕ) : gdn g = ((gd g:ℕ):ℤ) := by unfold gdn gd;norm_cast
theorem gup_nat (g : ℕ) : gup g = ((gu g:ℕ):ℤ) := nc_cup (d:=20971520) (by norm_num) rfl rfl
theorem credLo_zero : credLo 0 = 0 := by unfold credLo dn;norm_num
/-! ### One box -/
def bf (v s m : ℕ) : ℕ := Nat.land (Nat.shiftRight v s) m
theorem half_lo (g : ℕ) : (g:ℤ)/2 = Int.ofNat (Nat.div g 2) := rfl
theorem half_hi (h : ℕ) : cup h 2 = Int.ofNat (Nat.div (Nat.succ h) 2) := nc_cup (d:=2) (by norm_num) rfl rfl
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Red
end
end
