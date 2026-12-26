/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import WitsBenchmark.W19Digits

@[expose] public section

/-! Second-order polynomials on a cube with a remainder, stored in three integers.
`Mem` says that a real number is given by the polynomial at one fixed cube point. -/
namespace W19
open Finset
set_option autoImplicit false

/-- Values of the slots: `μ` for linear slots, `ν` for quadratic ones. -/
structure Marks (L : ℕ) where
  μ : ℕ → ℝ
  ν : ℕ → ℝ
  on : ℕ → Prop
  μ_le : ∀ s, |μ s| ≤ 1
  ν_le : ∀ s, |ν s| ≤ 1
  room : ∀ s t, on s → on t → s + t < L
  mul : ∀ s t, on s → on t → ν (s+t) = μ s * μ t

def pair (L : ℕ) (y : ℕ → ℝ) (f : ℕ → ℤ) : ℝ := ∑ s ∈ range L, (f s:ℝ) * y s
def norm1 (L : ℕ) (f : ℕ → ℤ) : ℤ := ∑ s ∈ range L, |f s|

section sums
variable {L : ℕ} {y : ℕ → ℝ} {f g : ℕ → ℤ}

theorem norm1_nonneg (L : ℕ) (f : ℕ → ℤ) : 0 ≤ norm1 L f := sum_nonneg fun _ _ => abs_nonneg _

theorem pair_le (h : ∀ s, |y s| ≤ 1) : |pair L y f| ≤ (norm1 L f:ℝ) := by
  unfold pair norm1
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (h s)

theorem pair_add : pair L y (fun s => f s+g s) = pair L y f + pair L y g := by
  unfold pair
  rw [←sum_add_distrib]
  exact sum_congr rfl fun s _ => by push_cast; ring

theorem pair_smul (k : ℤ) : pair L y (fun s => k*f s) = k * pair L y f := by
  unfold pair
  rw [mul_sum]
  exact sum_congr rfl fun s _ => by push_cast; ring

theorem norm1_add : norm1 L (fun s => f s+g s) ≤ norm1 L f + norm1 L g := by
  unfold norm1
  rw [←sum_add_distrib]
  exact sum_le_sum fun s _ => abs_add_le _ _

theorem norm1_smul (k : ℤ) : norm1 L (fun s => k*f s) = |k| * norm1 L f := by
  unfold norm1
  rw [mul_sum]
  exact sum_congr rfl fun s _ => abs_mul _ _

theorem enc_smul (K L : ℕ) (k : ℤ) (f : ℕ → ℤ) : enc K L (fun s => k*f s) = k * enc K L f := by
  unfold enc
  rw [mul_sum]
  exact sum_congr rfl fun s _ => by ring

/-- Digits of a product. -/
def conv (L : ℕ) (f g : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ range L, ∑ j ∈ range L, if i+j = k then f i * g j else 0

theorem conv_sum {R : Type*} [CommRing R] (w : ℕ → R)
    (h : ∀ i j, f i ≠ 0 → g j ≠ 0 → i+j < L) :
    ∑ k ∈ range L, ((conv L f g k:ℤ):R) * w k =
      ∑ i ∈ range L, ∑ j ∈ range L, ((f i:ℤ):R) * ((g j:ℤ):R) * w (i+j) := by
  have h₁ : ∀ k, ((conv L f g k:ℤ):R) * w k =
      ∑ i ∈ range L, ∑ j ∈ range L, if i+j = k then ((f i:ℤ):R)*((g j:ℤ):R)*w (i+j) else 0 := by
    intro k
    unfold conv
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with hk
    · rw [hk]
    · rw [zero_mul]
  rw [sum_congr rfl fun k _ => h₁ k,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_ite_eq]
  split_ifs with hk
  · rfl
  by_cases hi : f i = 0
  · rw [hi,Int.cast_zero,zero_mul,zero_mul]
  by_cases hj : g j = 0
  · rw [hj,Int.cast_zero,mul_zero,zero_mul]
  exact absurd (mem_range.mpr (h i j hi hj)) hk

theorem conv_norm : norm1 L (conv L f g) ≤ norm1 L f * norm1 L g := by
  have h₁ : ∀ k, |conv L f g k| ≤
      ∑ i ∈ range L, ∑ j ∈ range L, if i+j = k then |f i| *|g j| else 0 := by
    intro k
    unfold conv
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    split_ifs
    · rw [abs_mul]
    · rw [abs_zero]
  unfold norm1
  refine (sum_le_sum fun k _ => h₁ k).trans ?_
  rw [sum_comm,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [sum_ite_eq]
  split_ifs
  · exact le_rfl
  · positivity
end sums

/-- Constants of a packed format: `k` digit bits, `L` slots, `s` fraction bits. -/
structure Shape where
  F : Fmt
  L : ℕ
  s : ℕ
  lim : ℕ
  pad : ℕ
  unit : ℕ

structure Shape.Fits (S : Shape) : Prop where
  fmt : S.F.Fits S.L
  lim : S.lim = 2^S.F.k
  pad : S.pad = 2*S.L+2
  unit : S.unit = 2^S.s
  room : S.s ≤ S.F.k
  wide : 112 ≤ S.F.k

/-- A polynomial `a + b + c` with norms `w` of `b`, `z` of `c`, and remainder `r`. -/
structure Q where
  a : ℤ
  b : ℤ
  c : ℤ
  w : ℕ
  z : ℕ
  r : ℕ

namespace Q
def mag (P : Q) : ℕ := P.a.natAbs + (P.w + P.z) + P.r
def dev (P : Q) : ℕ := P.w + P.z + P.r
def const (a : ℤ) (r : ℕ) : Q := ⟨a,0,0,0,0,r⟩
def add (P R : Q) : Q := ⟨P.a+R.a,P.b+R.b,P.c+R.c,P.w+R.w,P.z+R.z,P.r+R.r⟩
def neg (P : Q) : Q := ⟨-P.a,-P.b,-P.c,P.w,P.z,P.r⟩
def sub (P R : Q) : Q := ⟨P.a-R.a,P.b-R.b,P.c-R.c,P.w+R.w,P.z+R.z,P.r+R.r⟩
def times (k : ℤ) (P : Q) : Q :=
  ⟨k*P.a,k*P.b,k*P.c,k.natAbs*P.w,k.natAbs*P.z,k.natAbs*P.r⟩
def raw (P R : Q) : Q :=
  let A := P.a.natAbs
  let B := R.a.natAbs
  ⟨P.a*R.a, P.a*R.b+R.a*P.b, P.a*R.c+R.a*P.c+P.b*R.b,
    A*R.w+B*P.w, A*R.z+B*P.z+P.w*R.w,
    P.r*R.mag + (A+(P.w+P.z))*R.r + P.w*R.z + P.z*(R.w+R.z)⟩
def straight (P : Q) : Q := ⟨P.a,P.b,0,P.w,0,0⟩
def pad (P : Q) (e : ℕ) : Q := ⟨P.a,P.b,P.c,P.w,P.z,P.r+e⟩
end Q

/-- Divide by `2^q`, round all digits, and recount the norms. -/
def Shape.down (S : Shape) (q : ℕ) (P : Q) : Q :=
  bif Nat.blt P.w S.lim && Nat.blt P.z S.lim then
    let b := S.F.cut q P.b
    let c := S.F.cut q P.c
    ⟨Int.shiftRight P.a q,b,c,S.F.size b,S.F.size c,P.r >>> q + S.pad⟩
  else ⟨0,0,0,0,0,P.mag >>> q + 1⟩
/-- Recount the norms. -/
def Shape.tidy (S : Shape) (P : Q) : Q :=
  bif Nat.blt P.w S.lim && Nat.blt P.z S.lim then
    ⟨P.a,P.b,P.c,S.F.size P.b,S.F.size P.c,P.r⟩
  else P
def Shape.mul (S : Shape) (P R : Q) : Q := S.down S.s (P.raw R)

/-- Membership at scale `2^e`. -/
structure Mem (S : Shape) (M : Marks S.L) (e : ℕ) (x : ℝ) (P : Q) : Prop where
  ex : ∃ f g : ℕ → ℤ, (∀ t, f t ≠ 0 → M.on t) ∧
    P.b = enc (S.F.k+1) S.L f ∧ P.c = enc (S.F.k+1) S.L g ∧
    norm1 S.L f ≤ P.w ∧ norm1 S.L g ≤ P.z ∧
    |x*2^e - (P.a + pair S.L M.μ f + pair S.L M.ν g)| ≤ P.r

section ops
variable {S : Shape} {M : Marks S.L} {e e' : ℕ} {x y : ℝ} {P R : Q}

theorem enc_zero (K L : ℕ) : enc K L (fun _ => 0) = 0 := by simp [enc]

theorem Mem.const (S : Shape) (M : Marks S.L) (e : ℕ) {x : ℝ} {a : ℤ} {r : ℕ}
    (h : |x*2^e-a| ≤ r) : Mem S M e x (Q.const a r) := by
  refine ⟨fun _ => 0,fun _ => 0,fun t ht => absurd rfl ht,(enc_zero _ _).symm,(enc_zero _ _).symm,
    by simp [norm1,Q.const],by simp [norm1,Q.const],?_⟩
  simpa [pair,Q.const] using h

/-- A bound alone is a membership. -/
theorem Mem.bound (S : Shape) (M : Marks S.L) (e : ℕ) {x : ℝ} {r : ℕ} (h : |x*2^e| ≤ r) :
    Mem S M e x ⟨0,0,0,0,0,r⟩ := Mem.const S M e (by simpa using h)

theorem natAbs_real (k : ℤ) : ((k.natAbs:ℕ):ℝ) = |(k:ℝ)| := by
  rw [Nat.cast_natAbs,Int.cast_abs]
theorem natAbs_int (k : ℤ) : ((k.natAbs:ℕ):ℤ) = |k| := Int.natCast_natAbs k

theorem Mem.mag (h : Mem S M e x P) : |x*2^e| ≤ P.mag := by
  obtain ⟨f,g,-,-,-,hf,hg,hx⟩ := h.ex
  have h₁ := pair_le (L:=S.L) (f:=f) M.μ_le
  have h₂ := pair_le (L:=S.L) (f:=g) M.ν_le
  have h₃ : (norm1 S.L f:ℝ) ≤ P.w := by exact_mod_cast hf
  have h₄ : (norm1 S.L g:ℝ) ≤ P.z := by exact_mod_cast hg
  have h₅ : ((P.mag:ℕ):ℝ) = |(P.a:ℝ)| + (P.w+P.z) + P.r := by
    unfold Q.mag
    push_cast [natAbs_real]
    rfl
  rw [h₅]
  have h₆ : x*2^e = P.a + pair S.L M.μ f + pair S.L M.ν g +
    (x*2^e - (P.a + pair S.L M.μ f + pair S.L M.ν g)) := by ring
  rw [h₆]
  refine (abs_add_le _ _).trans ?_
  have h₇ := (abs_add_le ((P.a:ℝ) + pair S.L M.μ f) (pair S.L M.ν g))
  have h₈ := (abs_add_le (P.a:ℝ) (pair S.L M.μ f))
  linarith

/-- Distance to the constant term. -/
theorem Mem.dev (h : Mem S M e x P) : |x*2^e - P.a| ≤ P.dev := by
  obtain ⟨f,g,-,-,-,hf,hg,hx⟩ := h.ex
  have h₁ := pair_le (L:=S.L) (f:=f) M.μ_le
  have h₂ := pair_le (L:=S.L) (f:=g) M.ν_le
  have h₃ : (norm1 S.L f:ℝ) ≤ P.w := by exact_mod_cast hf
  have h₄ : (norm1 S.L g:ℝ) ≤ P.z := by exact_mod_cast hg
  have h₆ : x*2^e - P.a = pair S.L M.μ f + pair S.L M.ν g +
    (x*2^e - (P.a + pair S.L M.μ f + pair S.L M.ν g)) := by ring
  rw [h₆]
  refine (abs_add_le _ _).trans ?_
  have h₇ := abs_add_le (pair S.L M.μ f) (pair S.L M.ν g)
  unfold Q.dev
  push_cast
  linarith

theorem Mem.weaken (h : Mem S M e x P) {n : ℕ} (hy : |y*2^e-x*2^e| ≤ n) :
    Mem S M e y (P.pad n) := by
  obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h.ex
  refine ⟨f,g,h₀,h₁,h₂,h₃,h₄,?_⟩
  unfold Q.pad
  push_cast
  have := abs_sub_le (y*2^e) (x*2^e) (P.a + pair S.L M.μ f + pair S.L M.ν g)
  linarith

theorem Mem.add (h : Mem S M e x P) (h' : Mem S M e y R) : Mem S M e (x+y) (P.add R) := by
  obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h.ex
  obtain ⟨f',g',k₀,k₁,k₂,k₃,k₄,k₅⟩ := h'.ex
  refine ⟨fun s => f s+f' s,fun s => g s+g' s,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    by_cases hf : f t = 0
    · exact k₀ t (by simpa [hf] using ht)
    · exact h₀ t hf
  · rw [←enc_add,←h₁,←k₁]; rfl
  · rw [←enc_add,←h₂,←k₂]; rfl
  · refine norm1_add.trans ?_
    unfold Q.add; push_cast; exact add_le_add h₃ k₃
  · refine norm1_add.trans ?_
    unfold Q.add; push_cast; exact add_le_add h₄ k₄
  · rw [pair_add,pair_add]
    unfold Q.add
    push_cast
    have he : (x+y)*2^e - ((P.a:ℝ)+R.a + (pair S.L M.μ f+pair S.L M.μ f') +
        (pair S.L M.ν g+pair S.L M.ν g')) =
        (x*2^e - (P.a + pair S.L M.μ f + pair S.L M.ν g)) +
        (y*2^e - (R.a + pair S.L M.μ f' + pair S.L M.ν g')) := by ring
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add h₅ k₅)

theorem Mem.times (h : Mem S M e x P) (k : ℤ) : Mem S M e (k*x) (P.times k) := by
  obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h.ex
  refine ⟨fun s => k*f s,fun s => k*g s,?_,?_,?_,?_,?_,?_⟩
  · exact fun t ht => h₀ t (right_ne_zero_of_mul ht)
  · rw [enc_smul,←h₁]; rfl
  · rw [enc_smul,←h₂]; rfl
  · rw [norm1_smul]
    unfold Q.times; push_cast [natAbs_int]; exact mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)
  · rw [norm1_smul]
    unfold Q.times; push_cast [natAbs_int]; exact mul_le_mul_of_nonneg_left h₄ (abs_nonneg _)
  · rw [pair_smul,pair_smul]
    unfold Q.times
    push_cast [natAbs_real]
    have he : (k:ℝ)*x*2^e - ((k:ℝ)*P.a + k*pair S.L M.μ f + k*pair S.L M.ν g) =
        k*(x*2^e - (P.a + pair S.L M.μ f + pair S.L M.ν g)) := by ring
    rw [he,abs_mul]
    exact mul_le_mul_of_nonneg_left h₅ (abs_nonneg _)

theorem Mem.neg (h : Mem S M e x P) : Mem S M e (-x) P.neg := by
  have hh := h.times (-1)
  have h₁ : P.times (-1) = P.neg := by simp [Q.times,Q.neg]
  have h₂ : ((-1:ℤ):ℝ)*x = -x := by push_cast; ring
  rwa [h₁,h₂] at hh

theorem Mem.sub (h : Mem S M e x P) (h' : Mem S M e y R) : Mem S M e (x-y) (P.sub R) := by
  have hh := h.add h'.neg
  have h₁ : P.add R.neg = P.sub R := by simp [Q.add,Q.neg,Q.sub,sub_eq_add_neg]
  rwa [h₁,←sub_eq_add_neg] at hh

/-- The polynomial without its quadratic part is an exact value of its own. -/
theorem Mem.straight (h : Mem S M e x P) : ∃ y, Mem S M e y P.straight := by
  obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h.ex
  refine ⟨(P.a + pair S.L M.μ f)/2^e,f,fun _ => 0,h₀,h₁,(enc_zero _ _).symm,h₃,
    by simp [norm1,Q.straight],?_⟩
  have he : ((2:ℝ)^e) ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ he]
  simp [Q.straight,pair]

theorem Mem.mulRaw (h : Mem S M e x P) (h' : Mem S M e' y R) :
    Mem S M (e+e') (x*y) (P.raw R) := by
  obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h.ex
  obtain ⟨f',g',k₀,k₁,k₂,k₃,k₄,k₅⟩ := h'.ex
  have hroom : ∀ i j, f i ≠ 0 → f' j ≠ 0 → i+j < S.L := fun i j hi hj =>
    M.room i j (h₀ i hi) (k₀ j hj)
  have hc : enc (S.F.k+1) S.L (conv S.L f f') = P.b*R.b := by
    have hh := conv_sum (R:=ℤ) (fun k => (2^(S.F.k+1):ℤ)^k) hroom
    simp only [Int.cast_id] at hh
    rw [enc,hh,h₁,k₁,enc,enc,sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  have hv : pair S.L M.ν (conv S.L f f') = pair S.L M.μ f * pair S.L M.μ f' := by
    have hh := conv_sum (R:=ℝ) M.ν hroom
    rw [pair,hh,pair,pair,sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hi : f i = 0
    · simp [hi]
    by_cases hj : f' j = 0
    · simp [hj]
    rw [M.mul i j (h₀ i hi) (k₀ j hj)]
    ring
  refine ⟨fun s => P.a*f' s+R.a*f s,fun s => P.a*g' s+R.a*g s+conv S.L f f' s,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    by_cases hf : f t = 0
    · refine k₀ t fun hf' => ht ?_
      simp [hf,hf']
    · exact h₀ t hf
  · rw [←enc_add,enc_smul,enc_smul,←h₁,←k₁]; rfl
  · rw [←enc_add,hc,←enc_add,enc_smul,enc_smul,←h₂,←k₂]; rfl
  · refine norm1_add.trans ?_
    rw [norm1_smul,norm1_smul]
    unfold Q.raw; push_cast [natAbs_int]
    exact add_le_add (mul_le_mul_of_nonneg_left k₃ (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h₃ (abs_nonneg _))
  · refine norm1_add.trans ?_
    refine (add_le_add norm1_add conv_norm).trans ?_
    rw [norm1_smul,norm1_smul]
    unfold Q.raw; push_cast [natAbs_int]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left k₄ (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h₄ (abs_nonneg _)))
      (mul_le_mul h₃ k₃ (norm1_nonneg _ _) (Int.natCast_nonneg _))
  · rw [pair_add,pair_add,pair_add,pair_smul,pair_smul,pair_smul,pair_smul,hv]
    set u := pair S.L M.μ f with hu
    set v := pair S.L M.ν g with hv'
    set u' := pair S.L M.μ f' with hu'
    set v' := pair S.L M.ν g' with hv''
    have a₁ : |u| ≤ P.w := (pair_le M.μ_le).trans (by exact_mod_cast h₃)
    have a₂ : |v| ≤ P.z := (pair_le M.ν_le).trans (by exact_mod_cast h₄)
    have a₃ : |u'| ≤ R.w := (pair_le M.μ_le).trans (by exact_mod_cast k₃)
    have a₄ : |v'| ≤ R.z := (pair_le M.ν_le).trans (by exact_mod_cast k₄)
    have hy : |y*2^e'| ≤ R.mag := h'.mag
    have hx : |(P.a:ℝ)+u+v| ≤ |(P.a:ℝ)| + (P.w+P.z) := by
      have b₁ := abs_add_le ((P.a:ℝ)+u) v
      have b₂ := abs_add_le (P.a:ℝ) u
      linarith
    have he : x*y*2^(e+e') - (((P.a*R.a:ℤ):ℝ) + ((P.a:ℝ)*u'+R.a*u) +
        ((P.a:ℝ)*v'+R.a*v+u*u')) =
        (x*2^e-(P.a+u+v))*(y*2^e') + ((P.a:ℝ)+u+v)*(y*2^e'-(R.a+u'+v')) + u*v' + v*(u'+v') := by
      push_cast
      rw [pow_add]
      ring
    change |x*y*2^(e+e') - (((P.a*R.a:ℤ):ℝ) + ((P.a:ℝ)*u'+R.a*u) +
        ((P.a:ℝ)*v'+R.a*v+u*u'))| ≤ _
    rw [he]
    have c₁ : |(x*2^e-(P.a+u+v))*(y*2^e')| ≤ P.r*R.mag := by
      rw [abs_mul]
      exact mul_le_mul h₅ hy (abs_nonneg _) (Nat.cast_nonneg _)
    have c₂ : |((P.a:ℝ)+u+v)*(y*2^e'-(R.a+u'+v'))| ≤ (|(P.a:ℝ)| + (P.w+P.z))*R.r := by
      rw [abs_mul]
      exact mul_le_mul hx k₅ (abs_nonneg _) (by positivity)
    have c₃ : |u*v'| ≤ P.w*R.z := by
      rw [abs_mul]
      exact mul_le_mul a₁ a₄ (abs_nonneg _) (Nat.cast_nonneg _)
    have c₄ : |v*(u'+v')| ≤ P.z*(R.w+R.z) := by
      rw [abs_mul]
      exact mul_le_mul a₂ ((abs_add_le _ _).trans (add_le_add a₃ a₄)) (abs_nonneg _)
        (Nat.cast_nonneg _)
    have hr : (((P.raw R).r:ℕ):ℝ) = P.r*R.mag + (|(P.a:ℝ)| + (P.w+P.z))*R.r + P.w*R.z +
        P.z*(R.w+R.z) := by
      unfold Q.raw
      push_cast [natAbs_real]
      ring
    rw [hr]
    have d₁ := abs_add_le ((x*2^e-(P.a+u+v))*(y*2^e') + ((P.a:ℝ)+u+v)*(y*2^e'-(R.a+u'+v')) + u*v')
      (v*(u'+v'))
    have d₂ := abs_add_le ((x*2^e-(P.a+u+v))*(y*2^e') + ((P.a:ℝ)+u+v)*(y*2^e'-(R.a+u'+v'))) (u*v')
    have d₃ := abs_add_le ((x*2^e-(P.a+u+v))*(y*2^e')) (((P.a:ℝ)+u+v)*(y*2^e'-(R.a+u'+v')))
    linarith

theorem shift_nat (r q : ℕ) : (r:ℝ)/2^q ≤ ((r >>> q:ℕ):ℝ) + 1 := by
  rw [Nat.shiftRight_eq_div_pow,div_le_iff₀ (by positivity)]
  have h := Nat.lt_div_mul_add (a:=r) (b:=2^q) (by positivity)
  have hh : (r:ℝ) < ((r/2^q:ℕ):ℝ)*2^q+2^q := by exact_mod_cast h
  linarith

theorem floor_err (d : ℤ) (q : ℕ) : |(d:ℝ)/2^q - ((d/2^q:ℤ):ℝ)| ≤ 1 := by
  have hp : (0:ℤ) < 2^q := by positivity
  have h₁ := Int.mul_ediv_add_emod d (2^q)
  have h₂ := Int.emod_nonneg d hp.ne'
  have h₃ := Int.emod_lt_of_pos d hp
  have hq : (0:ℝ) < 2^q := by positivity
  have he : (d:ℝ)/2^q - ((d/2^q:ℤ):ℝ) = ((d%2^q:ℤ):ℝ)/2^q := by
    rw [div_sub' hq.ne',div_left_inj' hq.ne']
    have : (d:ℝ) = 2^q*((d/2^q:ℤ):ℝ)+((d%2^q:ℤ):ℝ) := by exact_mod_cast h₁.symm
    linarith
  rw [he,abs_of_nonneg (div_nonneg (by exact_mod_cast h₂) hq.le),div_le_one hq]
  exact_mod_cast h₃.le

theorem pair_floor {L : ℕ} {y : ℕ → ℝ} (h : ∀ s, |y s| ≤ 1) (f : ℕ → ℤ) (q : ℕ) :
    |pair L y f/2^q - pair L y (fun s => f s/2^q)| ≤ L := by
  unfold pair
  rw [sum_div,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun s _ => ?_).trans (by simp)
  have he : (f s:ℝ)*y s/2^q - ((f s/2^q:ℤ):ℝ)*y s = ((f s:ℝ)/2^q-((f s/2^q:ℤ):ℝ))*y s := by ring
  rw [he,abs_mul]
  exact mul_le_one₀ (floor_err _ _) (abs_nonneg _) (h s)

theorem size_rep (hS : S.Fits) {f : ℕ → ℤ} {N : ℤ} {w : ℕ} (hN : N = enc (S.F.k+1) S.L f)
    (hf : norm1 S.L f ≤ w) (hw : w < S.lim) : norm1 S.L f ≤ S.F.size N := by
  rw [hS.lim] at hw
  exact (hS.fmt.size_eq hN hf hw).ge

theorem Mem.tidy (hS : S.Fits) (h : Mem S M e x P) : Mem S M e x (S.tidy P) := by
  unfold Shape.tidy
  cases ht : (Nat.blt P.w S.lim && Nat.blt P.z S.lim)
  · exact h
  rw [Bool.and_eq_true] at ht
  have hw : P.w < S.lim := Nat.blt_eq.mp ht.1
  have hz : P.z < S.lim := Nat.blt_eq.mp ht.2
  obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h.ex
  exact ⟨f,g,h₀,h₁,h₂,size_rep hS h₁ h₃ hw,size_rep hS h₂ h₄ hz,h₅⟩

theorem cut_rep (hS : S.Fits) {f : ℕ → ℤ} {N : ℤ} {w q : ℕ} (hN : N = enc (S.F.k+1) S.L f)
    (hf : norm1 S.L f ≤ w) (hw : w < S.lim) (hq : q ≤ S.F.k) :
    S.F.cut q N = enc (S.F.k+1) S.L (fun s => f s/2^q) ∧
    norm1 S.L (fun s => f s/2^q) ≤ S.F.size (S.F.cut q N) := by
  rw [hS.lim] at hw
  have hd : ∀ s < S.L, |f s| < 2^S.F.k := by
    intro s hs
    have h₁ : |f s| ≤ norm1 S.L f :=
      single_le_sum (f:=fun s => |f s|) (fun _ _ => abs_nonneg _) (mem_range.mpr hs)
    have h₂ : (w:ℤ) < 2^S.F.k := by exact_mod_cast hw
    linarith
  have hc := hS.fmt.cut_eq hN hd hq
  refine ⟨hc,(hS.fmt.size_eq hc (w:=w) ?_ hw).ge⟩
  exact (sum_le_sum fun s _ => Int.abs_ediv_le_abs _ _).trans hf

theorem Mem.down (hS : S.Fits) {q : ℕ} (hq : q ≤ S.F.k) (h : Mem S M (e+q) x P) :
    Mem S M e x (S.down q P) := by
  have hp : (0:ℝ) < 2^q := by positivity
  have hx : x*2^e = x*2^(e+q)/2^q := by rw [pow_add]; field_simp
  unfold Shape.down
  cases ht : (Nat.blt P.w S.lim && Nat.blt P.z S.lim)
  · refine Mem.bound S M e ?_
    rw [hx,abs_div,abs_of_pos hp]
    exact ((div_le_div_iff_of_pos_right hp).mpr h.mag).trans
      ((shift_nat _ _).trans (by push_cast; exact le_rfl))
  rw [Bool.and_eq_true] at ht
  have hw : P.w < S.lim := Nat.blt_eq.mp ht.1
  have hz : P.z < S.lim := Nat.blt_eq.mp ht.2
  obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h.ex
  obtain ⟨c₁,c₂⟩ := cut_rep hS h₁ h₃ hw hq
  obtain ⟨d₁,d₂⟩ := cut_rep hS h₂ h₄ hz hq
  refine ⟨fun s => f s/2^q,fun s => g s/2^q,?_,c₁,d₁,c₂,d₂,?_⟩
  · intro t ht
    refine h₀ t fun hf => ht ?_
    simp [hf]
  change |x*2^e - (((Int.shiftRight P.a q:ℤ):ℝ) + pair S.L M.μ (fun s => f s/2^q) +
    pair S.L M.ν (fun s => g s/2^q))| ≤ ((P.r >>> q + S.pad:ℕ):ℝ)
  have hs : Int.shiftRight P.a q = P.a/2^q := by
    have := Int.shiftRight_eq_div_pow P.a q
    push_cast at this
    exact this
  rw [hs,hx,hS.pad]
  have e₁ := floor_err P.a q
  have e₂ := pair_floor (L:=S.L) M.μ_le f q
  have e₃ := pair_floor (L:=S.L) M.ν_le g q
  have e₄ : |x*2^(e+q)/2^q - (P.a + pair S.L M.μ f + pair S.L M.ν g)/2^q| ≤ P.r/2^q := by
    rw [←sub_div,abs_div,abs_of_pos hp]
    exact (div_le_div_iff_of_pos_right hp).mpr h₅
  have e₅ := shift_nat P.r q
  have he : x*2^(e+q)/2^q - (((P.a/2^q:ℤ):ℝ) + pair S.L M.μ (fun s => f s/2^q) +
      pair S.L M.ν (fun s => g s/2^q)) =
      (x*2^(e+q)/2^q - (P.a + pair S.L M.μ f + pair S.L M.ν g)/2^q) +
      ((P.a:ℝ)/2^q - ((P.a/2^q:ℤ):ℝ)) +
      (pair S.L M.μ f/2^q - pair S.L M.μ (fun s => f s/2^q)) +
      (pair S.L M.ν g/2^q - pair S.L M.ν (fun s => g s/2^q)) := by ring
  rw [he]
  push_cast
  have a₁ := abs_add_three (x*2^(e+q)/2^q - (P.a + pair S.L M.μ f + pair S.L M.ν g)/2^q)
    ((P.a:ℝ)/2^q - ((P.a/2^q:ℤ):ℝ)) (pair S.L M.μ f/2^q - pair S.L M.μ (fun s => f s/2^q))
  have a₂ := abs_add_le ((x*2^(e+q)/2^q - (P.a + pair S.L M.μ f + pair S.L M.ν g)/2^q) +
    ((P.a:ℝ)/2^q - ((P.a/2^q:ℤ):ℝ)) + (pair S.L M.μ f/2^q - pair S.L M.μ (fun s => f s/2^q)))
    (pair S.L M.ν g/2^q - pair S.L M.ν (fun s => g s/2^q))
  push_cast at e₁ a₁ a₂ ⊢
  linarith

theorem Mem.mul (hS : S.Fits) (h : Mem S M S.s x P) (h' : Mem S M S.s y R) :
    Mem S M S.s (x*y) (S.mul P R) := (h.mulRaw h').down hS hS.room

/-- Multiplication by `k/2^q`. -/
def Shape.scale (S : Shape) (k : ℤ) (q : ℕ) (P : Q) : Q := S.down q (P.times k)

theorem Mem.scale (hS : S.Fits) {q : ℕ} (hq : q ≤ S.F.k) (h : Mem S M e x P) (k : ℤ) :
    Mem S M e (x*(k/2^q)) (S.scale k q P) := by
  refine Mem.down hS hq ?_
  obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := (h.times k).ex
  refine ⟨f,g,h₀,h₁,h₂,h₃,h₄,?_⟩
  have he : x*((k:ℝ)/2^q)*2^(e+q) = k*x*2^e := by rw [pow_add]; field_simp
  rwa [he]

end ops
end W19
