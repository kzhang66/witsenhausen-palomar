/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V21Far_M

@[expose] public section

/-! Marks built from the values of the axes, and Chebyshev series of packs. -/
namespace W19
open Finset
set_option autoImplicit false

/-- Positions of the axes: all pairwise sums are different. -/
structure Ruler (N L : ℕ) where
  m : Fin N → ℕ
  room : ∀ i j, m i + m j < L
  inj : ∀ i j, m i = m j → i = j
  sidon : ∀ i j k l, m i + m j = m k + m l → (i = k ∧ j = l) ∨ (i = l ∧ j = k)

namespace Ruler
variable {N L : ℕ} (r : Ruler N L) (z : Fin N → ℝ)
open Classical in
noncomputable def lin (s : ℕ) : ℝ := if h : ∃ i, r.m i = s then z h.choose else 0
open Classical in
noncomputable def quad (s : ℕ) : ℝ :=
  if h : ∃ p : Fin N × Fin N, r.m p.1 + r.m p.2 = s then z h.choose.1 * z h.choose.2 else 0

theorem lin_at (i : Fin N) : r.lin z (r.m i) = z i := by
  have h : ∃ k, r.m k = r.m i := ⟨i,rfl⟩
  unfold lin
  rw [dif_pos h,r.inj _ _ h.choose_spec]
theorem quad_at (i j : Fin N) : r.quad z (r.m i+r.m j) = z i*z j := by
  have h : ∃ p : Fin N × Fin N, r.m p.1 + r.m p.2 = r.m i + r.m j := ⟨(i,j),rfl⟩
  unfold quad
  rw [dif_pos h]
  rcases r.sidon _ _ _ _ h.choose_spec with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [h₁,h₂]
  · rw [h₁,h₂,mul_comm]

noncomputable def marks (hz : ∀ i, |z i| ≤ 1) : Marks L where
  μ := r.lin z
  ν := r.quad z
  on := fun s => ∃ i, r.m i = s
  μ_le := fun s => by
    unfold lin
    split_ifs with h
    · exact hz _
    · simp
  ν_le := fun s => by
    unfold quad
    split_ifs with h
    · rw [abs_mul]
      exact mul_le_one₀ (hz _) (abs_nonneg _) (hz _)
    · simp
  room := by
    rintro s t ⟨i,rfl⟩ ⟨j,rfl⟩
    exact r.room i j
  mul := by
    rintro s t ⟨i,rfl⟩ ⟨j,rfl⟩
    rw [r.quad_at,r.lin_at,r.lin_at]
end Ruler

def rulerCheck (N L : ℕ) (m : Fin N → ℕ) : Bool :=
  decide ((∀ i j, m i + m j < L) ∧ (∀ i j, m i = m j → i = j) ∧
    ∀ i j k l, m i + m j = m k + m l → (i = k ∧ j = l) ∨ (i = l ∧ j = k))
def Ruler.of {N L : ℕ} (m : Fin N → ℕ) (h : rulerCheck N L m = true) : Ruler N L :=
  have h' := of_decide_eq_true h
  ⟨m,h'.1,h'.2.1,h'.2.2⟩

def pos10 : Fin 10 → ℕ := ![0,1,6,10,23,26,34,41,53,55]
def pos13 : Fin 13 → ℕ := ![0,2,5,25,37,43,59,70,85,89,98,99,106]
def ruler10 : Ruler 10 111 := Ruler.of pos10 (by decide +kernel)
def ruler13 : Ruler 13 213 := Ruler.of pos13 (by decide +kernel)

/-- A pack with one linear digit `k` in slot `s`. -/
def Shape.axis (S : Shape) (s : ℕ) (k : ℤ) : Q := ⟨0,k*(2^(S.F.k+1):ℤ)^s,0,k.natAbs,0,1⟩

theorem axis_ok {S : Shape} (M : Marks S.L) {s : ℕ} (hs : M.on s) (hL : s < S.L) {c : ℝ} {k : ℤ}
    (hc : |c*2^56-k| ≤ 1) : Mem S M 56 (c*M.μ s) (S.axis s k) := by
  refine ⟨fun t => if t = s then k else 0,fun _ => 0,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    by_cases h : t = s
    · exact h ▸ hs
    · simp [h] at ht
  · unfold Shape.axis enc
    rw [sum_eq_single_of_mem s (mem_range.mpr hL) (fun t _ ht => by simp [ht])]
    simp
  · simp [Shape.axis,enc]
  · unfold Shape.axis norm1
    rw [sum_eq_single_of_mem s (mem_range.mpr hL) (fun t _ ht => by simp [ht])]
    simp
  · simp [Shape.axis,norm1]
  · have h₁ : pair S.L M.μ (fun t => if t = s then k else 0) = k*M.μ s := by
      unfold pair
      rw [sum_eq_single_of_mem s (mem_range.mpr hL) (fun t _ ht => by simp [ht])]
      simp
    have h₂ : pair S.L M.ν (fun _ => (0:ℤ)) = 0 := by simp [pair]
    rw [h₁,h₂]
    unfold Shape.axis
    simp only [Int.cast_zero,zero_add,add_zero,Nat.cast_one]
    have h₃ : c*M.μ s*2^56-(k:ℝ)*M.μ s = (c*2^56-k)*M.μ s := by ring
    rw [h₃,abs_mul]
    exact mul_le_one₀ hc (abs_nonneg _) (M.μ_le s)

/-! ### Chebyshev series -/
/-- Same recursion as the profile polynomials. -/
noncomputable def chebR : ℕ → ℝ → ℝ
  | 0,_ => 1
  | 1,x => x
  | n+2,x => 2*x*chebR (n+1) x-chebR n x

/-- `∑ T_{k+i}(x) c_i` for real coefficients. -/
noncomputable def seriesR (x : ℝ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | _,_,0 => 0
  | k,c,n+1 => chebR k x*c 0+seriesR x (k+1) (fun i => c (i+1)) n

variable {S : Shape} {M : Marks S.L}

/-- The packs of `T_0, ..., T_n`. -/
def Shape.chebs (S : Shape) (x : Q) : ℕ → Q → Q → List Q
  | 0,_,_ => []
  | n+1,A,B => A.force fun A => A :: S.chebs x n B (S.tidy (((S.mul x B).times 2).sub A))

theorem chebs_ok (hS : S.Fits) (hs : S.s = 56) {x : ℝ} {X : Q} (hx : Mem S M 56 x X) (n k : ℕ)
    {A B : Q} (hA : Mem S M 56 (chebR k x) A) (hB : Mem S M 56 (chebR (k+1) x) B) :
    HasL S M 56 (fun i => chebR (k+i) x) (S.chebs X n A B) := by
  induction n generalizing k A B with
  | zero => trivial
  | succ n ih =>
    unfold Shape.chebs
    rw [Q.force_eq]
    refine ⟨by simpa using hA,?_⟩
    have h₁ : Mem S M 56 (chebR (k+2) x) (S.tidy (((S.mul X B).times 2).sub A)) := by
      have h₂ := (((hx.times' hS hs hB).times 2).sub hA).tidy hS
      have h₃ : ((2:ℤ):ℝ)*(x*chebR (k+1) x)-chebR k x = chebR (k+2) x := by
        rw [chebR]
        push_cast
        ring
      rwa [h₃] at h₂
    have h₄ := ih (k+1) hB h₁
    simpa [Nat.add_assoc,Nat.add_comm 1] using h₄

/-- Sum of constants times packs; the constants are known to one unit at scale `2^60`. -/
def lcomb : List ℤ → List Q → Q
  | c::cs,P::l => ((P.times c).pad P.mag).add (lcomb cs l)
  | _,_ => zeroQ
/-- `∑ c_i y_i`. -/
noncomputable def lsum : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ
  | _,_,0 => 0
  | c,y,n+1 => c 0*y 0+lsum (fun i => c (i+1)) (fun i => y (i+1)) n
def Near (c : ℕ → ℝ) : List ℤ → Prop
  | [] => True
  | k::l => |c 0*2^60-k| ≤ 1 ∧ Near (fun i => c (i+1)) l

theorem lcomb_ok {c y : ℕ → ℝ} {k : List ℤ} {l : List Q} (hc : Near c k) (hl : HasL S M 56 y l)
    (h : k.length ≤ l.length) : Mem S M (56+60) (lsum c y k.length) (lcomb k l) := by
  induction k generalizing c y l with
  | nil => simpa [lsum,lcomb] using zeroQ_ok S M (56+60)
  | cons a k ih =>
    cases l with
    | nil => simp at h
    | cons P l =>
      have h₁ := hl.1.coefs hc.1
      have h₂ := ih hc.2 hl.2 (by simpa using h)
      have h₃ := h₁.add h₂
      simp only [List.length_cons,lsum,lcomb]
      rwa [mul_comm (y 0)] at h₃

theorem lsum_cheb (x : ℝ) (c : ℕ → ℝ) (k n : ℕ) :
    lsum c (fun i => chebR (k+i) x) n = seriesR x k c n := by
  induction n generalizing k c with
  | zero => rfl
  | succ n ih =>
    simp only [lsum,seriesR,add_zero]
    rw [mul_comm,←ih]
    congr 2
    funext i
    congr 1
    omega

/-- A curve in the parameter: constants against the common list of Chebyshev packs. -/
def Shape.curve (S : Shape) (T : List Q) (c : List ℤ) : Q := S.down 60 (lcomb c T)
theorem curve_ok (hS : S.Fits) {x : ℝ} {T : List Q} (hT : HasL S M 56 (fun i => chebR i x) T)
    {c : ℕ → ℝ} {k : List ℤ} (hc : Near c k) (h : k.length ≤ T.length) :
    Mem S M 56 (seriesR x 0 c k.length) (S.curve T k) := by
  have h₁ := lcomb_ok hc hT h
  have h₂ := lsum_cheb x c 0 k.length
  simp only [Nat.zero_add] at h₂
  rw [h₂] at h₁
  exact Mem.down hS (by have := hS.wide; omega) h₁

/-- A Chebyshev series whose argument and coefficients are packs. -/
def Shape.poly (S : Shape) (v : Q) : List Q → Q → Q → Q → Q
  | [],_,_,o => o
  | c::l,A,B,o => (o.add (S.mul c A)).force fun o => A.force fun A =>
      S.poly v l B (S.tidy (((S.mul v B).times 2).sub A)) o
theorem poly_ok (hS : S.Fits) (hs : S.s = 56) {x : ℝ} {X : Q} (hx : Mem S M 56 x X) {c : ℕ → ℝ}
    {l : List Q} (hl : HasL S M 56 c l) (k : ℕ) {A B O : Q} {o : ℝ} (hA : Mem S M 56 (chebR k x) A)
    (hB : Mem S M 56 (chebR (k+1) x) B) (hO : Mem S M 56 o O) :
    Mem S M 56 (o+seriesR x k c l.length) (S.poly X l A B O) := by
  induction l generalizing k c A B o O with
  | nil => simpa [seriesR,Shape.poly] using hO
  | cons P l ih =>
    unfold Shape.poly
    rw [Q.force_eq,Q.force_eq]
    have h₁ : Mem S M 56 (chebR (k+2) x) (S.tidy (((S.mul X B).times 2).sub A)) := by
      have h₂ := (((hx.times' hS hs hB).times 2).sub hA).tidy hS
      have h₃ : ((2:ℤ):ℝ)*(x*chebR (k+1) x)-chebR k x = chebR (k+2) x := by
        rw [chebR]
        push_cast
        ring
      rwa [h₃] at h₂
    have h₂ := hO.add (hl.1.times' hS hs hA)
    have h₃ := ih hl.2 (k+1) hB h₁ h₂
    simp only [List.length_cons,seriesR]
    rwa [add_assoc,mul_comm (c 0)] at h₃

end W19
