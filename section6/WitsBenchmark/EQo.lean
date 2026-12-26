/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EL
public import WitsBenchmark.V14PhaseHessianUnpadded

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
/-! Endpoint matrix, part 38: interval products with center and radius. -/
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Red.EP
open V13.FixedPath V11 V13.Flow Phase Phase.Ellipse Phase.Hessian
/-- a weight box around q with relative width δ and rounding by one unit -/
def QOK (Q : Parts) (q δ : ℝ) : Prop :=
  (0 ≤ q ∧ (1-δ)*q-1 ≤ Q.lp ∧ (Q.hp:ℝ) ≤ (1+δ)*q+1 ∧ (Q.ln:ℝ) ≤ 1) ∨ (q ≤ 0 ∧ (1-δ)*(-q)-1 ≤ Q.hn ∧ (Q.ln:ℝ) ≤ (1+δ)*(-q)+1 ∧ (Q.hp:ℝ) ≤ 1)
def GOK (g : Parts) (Z R : ℝ) : Prop :=
  (g.lp:ℝ)-g.ln = Z-R ∧ (g.hp:ℝ)-g.hn = Z+R ∧ (g.lp:ℝ)+g.ln = |Z-R| ∧ (g.hp:ℝ)+g.hn = |Z+R|
theorem ext_ok (Z z0 r n : ℕ) : GOK (extendBy ⟨Z,z0+r,Z+r,z0⟩ n) ((Z:ℝ)-z0) (r+n) ∧ Engine.upper (extendBy ⟨Z,z0+r,Z+r,z0⟩ n) = adN Z z0+(r+n) := by
  have aux (a b : ℕ) : ((a-b:ℕ):ℝ)-((b-a:ℕ):ℝ) = (a:ℝ)-b ∧ ((a-b:ℕ):ℝ)+((b-a:ℕ):ℝ) = |(a:ℝ)-b| := by
    rcases le_total a b with h|h
    · have h' : (a:ℝ) ≤ b := by exact_mod_cast h
      rw [Nat.sub_eq_zero_of_le h,Nat.cast_sub h,abs_of_nonpos (by linarith)]; constructor <;> push_cast <;> ring
    · have h' : (b:ℝ) ≤ a := by exact_mod_cast h
      rw [Nat.sub_eq_zero_of_le h,Nat.cast_sub h,abs_of_nonneg (by linarith)]; constructor <;> push_cast <;> ring
  have a₁ := aux (Z+0) (z0+r+n)
  have a₂ := aux (Z+r+n) (z0+0)
  constructor
  · refine ⟨?_,?_,?_,?_⟩
    · exact a₁.1.trans (by push_cast; ring)
    · exact a₂.1.trans (by push_cast; ring)
    · exact a₁.2.trans (by push_cast; congr 1; ring)
    · exact a₂.2.trans (by push_cast; congr 1; ring)
  · change Nat.max ((z0+r+n)-(Z+0)) ((Z+r+n)-(z0+0)) = (Z-z0)+(z0-Z)+(r+n)
    rw [show ∀ a b : ℕ, Nat.max a b = max a b from fun _ _ => rfl]; omega
theorem prod_ok {Q g : Parts} {q δ Z R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hQ : QOK Q q δ) (hg : GOK g Z R) :
    q*Z-(|q| *(R+δ*(|Z|+R))+2*(|Z|+R)) ≤ (lowZ (partsProduct Q g):ℝ) ∧ (highZ (partsProduct Q g):ℝ) ≤ q*Z+(|q| *(R+δ*(|Z|+R))+2*(|Z|+R)) := by
  obtain ⟨g₁,g₂,g₃,g₄⟩ := hg
  have b₁ : |Z-R| ≤ |Z|+R := (abs_sub _ _).trans (by rw [abs_of_nonneg hR])
  have b₂ : |Z+R| ≤ |Z|+R := (abs_add_le _ _).trans (by rw [abs_of_nonneg hR])
  have eL : (lowZ (partsProduct Q g):ℝ) = Q.lp*g.lp+Q.hn*g.hn-(Q.hp*g.ln+Q.ln*g.hp) := by unfold lowZ partsProduct; push_cast [Nat.add_eq,Nat.mul_eq]; ring
  have eH : (highZ (partsProduct Q g):ℝ) = Q.hp*g.hp+Q.ln*g.ln-(Q.lp*g.hn+Q.hn*g.lp) := by unfold highZ partsProduct; push_cast [Nat.add_eq,Nat.mul_eq]; ring
  rw [eL,eH]
  have p₁ : (0:ℝ) ≤ g.lp := Nat.cast_nonneg _
  have p₂ : (0:ℝ) ≤ g.ln := Nat.cast_nonneg _
  have p₃ : (0:ℝ) ≤ g.hp := Nat.cast_nonneg _
  have p₄ : (0:ℝ) ≤ g.hn := Nat.cast_nonneg _
  have q₁ : (0:ℝ) ≤ Q.lp := Nat.cast_nonneg _
  have q₂ : (0:ℝ) ≤ Q.ln := Nat.cast_nonneg _
  have q₃ : (0:ℝ) ≤ Q.hp := Nat.cast_nonneg _
  have q₄ : (0:ℝ) ≤ Q.hn := Nat.cast_nonneg _
  generalize (g.lp:ℝ) = a at *
  generalize (g.ln:ℝ) = b at *
  generalize (g.hp:ℝ) = c at *
  generalize (g.hn:ℝ) = d at *
  have hab : a+b ≤ |Z|+R := by linarith
  have hcd : c+d ≤ |Z|+R := by linarith
  have eZ : Z = a-b+R := by linarith
  have eZ' : Z = c-d-R := by linarith
  generalize |Z| = z at *
  rcases hQ with ⟨h,h₁,h₂,h₃⟩|⟨h,h₁,h₂,h₃⟩
  · rw [abs_of_nonneg h]
    have m₁ := mul_le_mul_of_nonneg_right h₁ p₁
    have m₂ := mul_le_mul_of_nonneg_right h₂ p₂
    have m₃ := mul_le_mul_of_nonneg_right h₃ p₃
    have m₄ := mul_nonneg q₄ p₄
    have n₁ := mul_le_mul_of_nonneg_right h₂ p₃
    have n₂ := mul_le_mul_of_nonneg_right h₃ p₂
    have n₃ := mul_le_mul_of_nonneg_right h₁ p₄
    have n₄ := mul_nonneg q₄ p₁
    have k₁ := mul_le_mul_of_nonneg_left hab (mul_nonneg h hδ)
    have k₂ := mul_le_mul_of_nonneg_left hcd (mul_nonneg h hδ)
    constructor
    · rw [show q*Z = q*(a-b+R) by rw [← eZ]]; nlinarith
    · rw [show q*Z = q*(c-d-R) by rw [← eZ']]; nlinarith
  · rw [abs_of_nonpos h]
    have h' : 0 ≤ -q := by linarith
    have m₁ := mul_le_mul_of_nonneg_right h₁ p₄
    have m₂ := mul_le_mul_of_nonneg_right h₂ p₃
    have m₃ := mul_le_mul_of_nonneg_right h₃ p₂
    have m₄ := mul_nonneg q₁ p₁
    have n₁ := mul_le_mul_of_nonneg_right h₂ p₂
    have n₂ := mul_le_mul_of_nonneg_right h₃ p₃
    have n₃ := mul_le_mul_of_nonneg_right h₁ p₁
    have n₄ := mul_nonneg q₁ p₄
    have k₁ := mul_le_mul_of_nonneg_left hab (mul_nonneg h' hδ)
    have k₂ := mul_le_mul_of_nonneg_left hcd (mul_nonneg h' hδ)
    constructor
    · rw [show q*Z = q*(c-d-R) by rw [← eZ']]; nlinarith
    · rw [show q*Z = q*(a-b+R) by rw [← eZ]]; nlinarith
theorem dv (a b : ℕ) (hb : 0 < b) : (a:ℝ)/b-1 ≤ ((a/b:ℕ):ℝ) ∧ ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b := by
  have h := div_le' a b hb
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have h₁ : ((a/b:ℕ):ℝ)*b ≤ a := h.1
  have h₂ : (a:ℝ) ≤ ((a/b:ℕ):ℝ)*b+b := h.2
  constructor
  · rw [sub_le_iff_le_add,div_le_iff₀ hb']; linarith
  · rw [le_div_iff₀ hb']; exact h₁
/-- a rounded weight box -/
theorem box_ok (z : ℤ) (d p p' : ℕ) (hd : 0 < d) {δ : ℝ} (hp : (p:ℝ) = 10000*(1-δ)) (hp' : (p':ℝ) = 10000*(1+δ)) :
    QOK (dividePositive (scalePositive (exactZ z) p p') d d) (10000*z/d) δ := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have v₁ := dv (Nat.mul z.toNat p) d hd
  have v₂ := dv (Nat.mul (-z).toNat p') d hd
  have v₃ := dv (Nat.mul z.toNat p') d hd
  have v₄ := dv (Nat.mul (-z).toNat p) d hd
  unfold QOK dividePositive scalePositive exactZ
  (try dsimp only)
  push_cast [Nat.mul_eq] at v₁ v₂ v₃ v₄ ⊢
  rw [hp] at v₁ v₄; rw [hp'] at v₂ v₃
  rcases le_total 0 z with h|h
  · left
    have e₁ : (z.toNat:ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg h
    have e₂ : (-z).toNat = 0 := by omega
    have h' : (0:ℝ) ≤ z := by exact_mod_cast h
    rw [e₁] at v₁ v₃; rw [e₂] at v₂ ⊢
    refine ⟨by positivity,?_,?_,?_⟩
    · refine le_trans (le_of_eq ?_) v₁.1; ring
    · refine (add_le_add_left v₃.2 1).trans (le_of_eq (by ring))
    · simp
  · right
    have e₁ : ((-z).toNat:ℝ) = -z := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -z)
    have e₂ : z.toNat = 0 := by omega
    have h' : (z:ℝ) ≤ 0 := by exact_mod_cast h
    rw [e₁] at v₂ v₄; rw [e₂] at v₃ ⊢
    refine ⟨?_,?_,?_,?_⟩
    · rw [div_le_iff₀ hd']; linarith
    · refine le_trans (le_of_eq ?_) v₄.1; ring
    · refine (add_le_add_left v₂.2 1).trans (le_of_eq (by ring))
    · simp
end Wits.Gaussian.V14.Red.EP
