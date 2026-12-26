/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.E19RunLit_T

@[expose] public section

/-! Compact stored totals, second form. A stored pack keeps only its linear part, with few bits per digit; what
is dropped (the low digits and the whole quadratic part) is paid in its remainder, and the kernel checks that
the remainder is large enough. A pack that is small against the sum over all segments keeps no digits at all.

Bits of a stored pack, low bits first. If the first byte `s` is below 128: `s` (8), `a+2^23` (24), `w` (16),
`r` (24), then the digits of the linear slots, biased; it stands for `2^s*(a,b,0,w,0,r)`. Otherwise the pack
has 16 bits, the first byte is `128+t` and the second is `r`; it stands for a remainder `2^t*r` alone.
As in `E19RunLit`, the decoding needs no proof, since the digits are compared with computed ones. -/
namespace W19.Cube
open Finset
set_option autoImplicit false
set_option Elab.async false

/-! ### The rounding lemma -/
/-- `X` with its linear digits cut to multiples of `t = 2^s`; the quadratic part goes to the remainder. -/
theorem _root_.W19.Mem.keep {S : Shape} {M : Marks S.L} (hS : S.Fits) {e s t w r : ℕ} {x : ℝ} {a b : ℤ} {X : Q}
    (hX : Mem S M e x X) (ht : t = 2^s) (h₀ : s ≤ S.F.k) (h₁ : X.w < S.lim) (h₂ : t*S.L < S.lim)
    (ha : Int.shiftRight X.a s = a) (hb : S.F.cut s X.b = b) (hw : S.F.size b ≤ w)
    (hr : S.F.size (X.b-b*t)+X.z+X.r+t ≤ t*r) : Mem S M e x ⟨a*t,b*t,0,t*w,0,t*r⟩ := by
  obtain ⟨f,g,k₀,k₁,k₂,k₃,k₄,k₅⟩ := hX.ex
  obtain ⟨c₁,c₂⟩ := cut_rep hS k₁ k₃ h₁ h₀
  rw [hb] at c₁ c₂
  have hp : (0:ℤ) < 2^s := by positivity
  have htz : (t:ℤ) = 2^s := by rw [ht]; push_cast; rfl
  -- the digits that are dropped
  have hd : X.b-b*t = enc (S.F.k+1) S.L (fun i => f i%2^s) := by
    rw [k₁,c₁,htz,mul_comm,←enc_smul,enc_sub]
    exact enc_congr fun i _ => by have := Int.mul_ediv_add_emod (f i) (2^s); linarith
  have hn : norm1 S.L (fun i => f i%2^s) ≤ ((t*S.L:ℕ):ℤ) := by
    unfold norm1
    refine (sum_le_sum (g:=fun _ => (t:ℤ)) fun i _ => ?_).trans (by simp [mul_comm])
    rw [abs_of_nonneg (Int.emod_nonneg _ hp.ne'),htz]
    exact (Int.emod_lt_of_pos _ hp).le
  have hz := size_rep hS hd hn h₂
  refine ⟨fun i => (t:ℤ)*(f i/2^s),fun _ => 0,?_,?_,(enc_zero _ _).symm,?_,by simp [norm1],?_⟩
  · intro i hi
    refine k₀ i fun hf => hi ?_
    simp [hf]
  · show b*t = _
    rw [enc_smul,←c₁,mul_comm]
  · rw [norm1_smul,abs_of_nonneg (Int.natCast_nonneg t)]
    push_cast
    exact mul_le_mul_of_nonneg_left (c₂.trans (by exact_mod_cast hw)) (Int.natCast_nonneg t)
  · have hs : a = X.a/2^s := by
      rw [←ha]
      have := Int.shiftRight_eq_div_pow X.a s
      push_cast at this
      exact this
    have e₁ : |(X.a:ℝ)-((a*t:ℤ):ℝ)| ≤ t := by
      have h₃ : X.a-a*t = X.a%2^s := by
        rw [hs,htz]
        have := Int.mul_ediv_add_emod X.a (2^s)
        linarith
      rw [←Int.cast_sub,h₃,abs_of_nonneg (by exact_mod_cast Int.emod_nonneg _ hp.ne')]
      have h₄ := (Int.emod_lt_of_pos X.a hp).le
      rw [←htz] at h₄
      have h₅ : ((X.a%2^s:ℤ):ℝ) ≤ ((t:ℤ):ℝ) := by rw [←htz]; exact_mod_cast h₄
      simpa using h₅
    have e₂ : pair S.L M.μ f-pair S.L M.μ (fun i => (t:ℤ)*(f i/2^s)) = pair S.L M.μ (fun i => f i%2^s) := by
      unfold pair
      rw [←sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      have h₃ : f i = (t:ℤ)*(f i/2^s)+f i%2^s := by rw [htz]; exact (Int.mul_ediv_add_emod _ _).symm
      have h₄ : (f i:ℝ) = (((t:ℤ)*(f i/2^s):ℤ):ℝ)+((f i%2^s:ℤ):ℝ) := by exact_mod_cast h₃
      rw [h₄]
      push_cast
      ring
    have e₃ : |pair S.L M.μ (fun i => f i%2^s)| ≤ ((S.F.size (X.b-b*t):ℕ):ℝ) :=
      (pair_le M.μ_le).trans (by exact_mod_cast hz)
    have e₄ : |pair S.L M.ν g| ≤ (X.z:ℝ) := (pair_le M.ν_le).trans (by exact_mod_cast k₄)
    have e₅ : ((S.F.size (X.b-b*t):ℕ):ℝ)+X.z+X.r+t ≤ ((t*r:ℕ):ℝ) := by exact_mod_cast hr
    have e₆ : pair S.L M.ν (fun _ => 0) = 0 := by simp [pair]
    show |x*2^e-(((a*t:ℤ):ℝ)+pair S.L M.μ (fun i => (t:ℤ)*(f i/2^s))+pair S.L M.ν (fun _ => 0))| ≤ ((t*r:ℕ):ℝ)
    rw [e₆]
    have e₇ : x*2^e-(((a*t:ℤ):ℝ)+pair S.L M.μ (fun i => (t:ℤ)*(f i/2^s))+0) =
        (x*2^e-(X.a+pair S.L M.μ f+pair S.L M.ν g))+((X.a:ℝ)-((a*t:ℤ):ℝ))+
        pair S.L M.μ (fun i => f i%2^s)+pair S.L M.ν g := by
      rw [←e₂]
      ring
    rw [e₇]
    have d₁ := abs_add_three (x*2^e-(X.a+pair S.L M.μ f+pair S.L M.ν g)) ((X.a:ℝ)-((a*t:ℤ):ℝ))
      (pair S.L M.μ (fun i => f i%2^s))
    have d₂ := abs_add_le (x*2^e-(X.a+pair S.L M.μ f+pair S.L M.ν g)+((X.a:ℝ)-((a*t:ℤ):ℝ))+
      pair S.L M.μ (fun i => f i%2^s)) (pair S.L M.ν g)
    linarith

/-! ### Stored packs -/
/-- Layout: bits of a pack with digits, mask of its digits, the steps that move them to the slots, their offset. -/
structure LayP where
  wide : ℕ
  mask : ℕ
  steps : List (ℕ × ℕ)
  offb : ℕ
/-- The fields of the lowest stored pack. -/
noncomputable def pk {α : Type} (C : LayP) (n : ℕ) (keep : ℕ → ℤ → ℤ → ℕ → ℕ → α) (drop : ℕ → ℕ → α) : α :=
  sN (Nat.land n 255) fun s =>
  Bool.rec (motive := fun _ => α) (drop (Nat.sub s 128) (Nat.land (Nat.shiftRight n 8) 255))
    (spread C.steps (Nat.land (Nat.shiftRight n 72) C.mask) fun u =>
      keep s (subZ (Nat.land (Nat.shiftRight n 8) 16777215) 8388608) (subZ u C.offb)
        (Nat.land (Nat.shiftRight n 32) 65535) (Nat.land (Nat.shiftRight n 48) 16777215)) (Nat.blt s 128)
/-- The lowest stored pack. -/
noncomputable def packAt (C : LayP) (n : ℕ) : Q :=
  pk C n (fun s a b w r => sN (Nat.pow 2 s) fun t =>
      ⟨mulZ a (Int.ofNat t),mulZ b (Int.ofNat t),Int.ofNat 0,Nat.mul t w,0,Nat.mul t r⟩)
    fun t r => ⟨Int.ofNat 0,Int.ofNat 0,Int.ofNat 0,0,0,Nat.mul (Nat.pow 2 t) r⟩
/-- What follows the lowest stored pack. -/
noncomputable def restAt (C : LayP) (n : ℕ) : ℕ :=
  Nat.shiftRight n (Bool.rec (motive := fun _ => ℕ) 16 C.wide (Nat.blt (Nat.land n 255) 128))
/-- `k` stored packs. -/
noncomputable def packs (C : LayP) (k n : ℕ) : List Q :=
  Nat.rec (motive := fun _ => ℕ → List Q) (fun _ => []) (fun _ ih n => packAt C n :: ih (restAt C n)) k n
noncomputable def skip (C : LayP) (k n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun n => n) (fun _ ih n => sN (restAt C n) ih) k n

/-- `X` lies in the lowest stored pack. -/
noncomputable def fits (S : Shape) (C : LayP) (X : Q) (n : ℕ) : Bool :=
  X.fc fun X => pk C n (fun s a b w r => sN (Nat.pow 2 s) fun t =>
      and (Nat.ble s S.F.k) (and (Nat.blt X.w S.lim) (and (Nat.blt (Nat.mul t S.L) S.lim)
        (and (beqZ (shrL s X.a) a) (and (beqZ (cutQ S.F s X.b) b) (and (Nat.ble (sizeL S.F b) w)
          (Nat.ble (Nat.add (Nat.add (Nat.add (sizeL S.F (FR.sub X.b (mulZ b (Int.ofNat t)))) X.z) X.r) t)
            (Nat.mul t r))))))))
    fun t r => Nat.ble X.magL (Nat.mul (Nat.pow 2 t) r)
theorem pk_cases (C : LayP) (n : ℕ) :
    (∃ s a b w r, ∀ {α : Type} (k : ℕ → ℤ → ℤ → ℕ → ℕ → α) (d : ℕ → ℕ → α), pk C n k d = k s a b w r) ∨
    ∃ t r, ∀ {α : Type} (k : ℕ → ℤ → ℤ → ℕ → ℕ → α) (d : ℕ → ℕ → α), pk C n k d = d t r := by
  cases h : Nat.blt (Nat.land n 255) 128
  · refine Or.inr ⟨Nat.sub (Nat.land n 255) 128,Nat.land (Nat.shiftRight n 8) 255,fun k d => ?_⟩
    unfold pk
    rw [sN_eq,h]
  · refine Or.inl ⟨Nat.land n 255,subZ (Nat.land (Nat.shiftRight n 8) 16777215) 8388608,
      subZ (spread C.steps (Nat.land (Nat.shiftRight n 72) C.mask) fun u => u) C.offb,
      Nat.land (Nat.shiftRight n 32) 65535,Nat.land (Nat.shiftRight n 48) 16777215,fun k d => ?_⟩
    unfold pk
    rw [sN_eq,h]
    exact spread_eq _ _ _
theorem fits_ok {S : Shape} {M : Marks S.L} (hS : S.Fits) {C : LayP} {X : Q} {n : ℕ} (h : fits S C X n = true)
    {e : ℕ} {x : ℝ} (hX : Mem S M e x X) : Mem S M e x (packAt C n) := by
  unfold fits at h
  unfold packAt
  rw [Q.fc_eq] at h
  rcases pk_cases C n with ⟨s,a,b,w,r,hk⟩ | ⟨t,r,hk⟩
  · rw [hk] at h ⊢
    simp only [sN_eq,mulZ_eq] at h ⊢
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      shrL_eq,cutQ_eq,sizeL_eq,sizeL_eq,FR.sub_eq] at h
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
    exact hX.keep hS (t:=Nat.pow 2 s) rfl (Nat.le_of_ble_eq_true h₀) (Nat.blt_eq.mp h₁) (Nat.blt_eq.mp h₂)
      (beqZ_ok h₃) (beqZ_ok h₄) (Nat.le_of_ble_eq_true h₅) (Nat.le_of_ble_eq_true h₆)
  · rw [hk] at h ⊢
    rw [Q.magL_eq] at h
    exact Mem.bound S M e (hX.mag.trans (by exact_mod_cast Nat.le_of_ble_eq_true h))

/-! ### Lists and totals, as in `E19RunLit` -/
/-- `Y` encloses everything that `X` encloses. -/
def Wider (S : Shape) (X Y : Q) : Prop := ∀ (M : Marks S.L) (x : ℝ), Mem S M 56 x X → Mem S M 56 x Y
noncomputable def fitsL (S : Shape) (C : LayP) (l : List Q) (k n : ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun k _ => Nat.beq k 0)
    (fun X _ ih k n => Nat.rec (motive := fun _ => Bool) false
      (fun k _ => and (fits S C X n) (sN (restAt C n) fun n => ih k n)) k) l k n
theorem fitsL_ok {S : Shape} (hS : S.Fits) {C : LayP} : ∀ {l : List Q} {k n : ℕ}, fitsL S C l k n = true →
    List.Forall₂ (Wider S) l (packs C k n)
  | [],k,n,h => by
    have h' : k = 0 := Nat.eq_of_beq_eq_true h
    subst h'
    exact .nil
  | X::l,0,n,h => Bool.noConfusion h
  | X::l,k+1,n,h => by
    have h' : (fits S C X n && sN (restAt C n) fun n => fitsL S C l k n) = true := h
    rw [Bool.and_eq_true,sN_eq] at h'
    exact .cons (fun _ _ => fits_ok hS h'.1) (fitsL_ok hS h'.2)

/-- The total that a compact literal stands for. -/
noncomputable def _root_.W19.Cube.Lit.tot (C : LayP) (P : Panel) (l : Lit) : Total :=
  ⟨l.site.map fun T => T.map fun n => packs C (P.MT+1) n,l.rem,
    l.ends.map fun n => (packs C P.U n,packAt C (skip C P.U n)),true⟩
noncomputable def fitsT (C : LayP) (P : Panel) (T : Total) (l : Lit) : Bool :=
  Total.rec (motive := fun _ => Bool) (fun site rem ends ok => and ok
    (and (allZ (fun t s => allZ (fun q n => fitsL P.S C q (Nat.succ P.MT) n) t s) site l.site)
    (and (allZ (fun t s => allZ Nat.beq t s) rem l.rem)
      (allZ (fun (e : List Q × Q) n => and (fitsL P.S C e.1 P.U n) (fits P.S C e.2 (skip C P.U n))) ends l.ends)))) T
end W19.Cube

