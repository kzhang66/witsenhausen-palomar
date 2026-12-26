/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- A fixed-point product of two factors in [0,1] stays in [0,1]. -/
theorem product_cap7 {x y d : ℤ} (hd : 0 < d) (hx : 0 ≤ x ∧ x ≤ d)
    (hy : 0 ≤ y ∧ y ≤ d) : 0 ≤ x*y/d ∧ x*y/d ≤ d :=
  ⟨Int.ediv_nonneg (mul_nonneg hx.1 hy.1) hd.le,
   Int.ediv_le_of_le_mul hd (mul_le_mul hx.2 hy.2 hy.1 hd.le)⟩

theorem signed_cap7 {x d b : ℤ} (hb : 0 < b) (hx : 0 ≤ x) (hl : x ≤ d*b) :
    -d ≤ -x/b ∧ -x/b ≤ 0 :=
  ⟨(Int.le_ediv_iff_mul_le hb).mpr (by rw [neg_mul]; exact neg_le_neg hl),
   Int.ediv_le_of_le_mul hb (by rw [zero_mul]; exact neg_nonpos.mpr hx)⟩

theorem gap_cap7 (u : ℤ) {d : ℤ} (hd : 0 < d) (r : Bool) :
    let z := if r then d-(u-u/d*d) else u-u/d*d
    0 ≤ z ∧ z ≤ d := by
  have h₀ := Int.ediv_mul_le u hd.ne'
  have h₁ := Int.lt_ediv_add_one_mul_self u hd
  rw [add_mul,one_mul] at h₁
  cases r <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem input_cap7 {z d : ℤ} (hd : 0 < d) (hz : 0 ≤ z ∧ z ≤ d) :
    (-d ≤ -(z^2)/(2*1024*135^2*d) ∧ -(z^2)/(2*1024*135^2*d) ≤ 0) ∧
    (-d ≤ -(2*z+d)/(2*1024*135^2) ∧ -(2*z+d)/(2*1024*135^2) ≤ 0) := by
  refine ⟨signed_cap7 (by positivity) (sq_nonneg _) ?_,signed_cap7 (by norm_num) ?_ ?_⟩
  · nlinarith [hz.1,hz.2]
  · omega
  · omega

theorem horner_cap7 {a d : ℤ} (hd : 0 < d) (ha : -d ≤ a ∧ a ≤ 0)
    (v : ℕ → ℤ) (h₀ : v 0 = d)
    (hs : ∀ j, v (j+1) = d + a*v j/(((82-j:ℕ):ℤ)*d))
    (j : ℕ) (hj : j ≤ 82) : 0 ≤ v j ∧ v j ≤ d := by
  induction j with
  | zero =>
    rw [h₀]
    exact ⟨hd.le,le_rfl⟩
  | succ j ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    have hp : d ≤ ((82-j:ℕ):ℤ)*d := le_mul_of_one_le_left hd.le (by omega)
    have hc : -a*v j ≤ d*(((82-j:ℕ):ℤ)*d) :=
      mul_le_mul (by omega) (h₂.trans hp) h₁ hd.le
    have hb := signed_cap7 (hd.trans_le hp) (mul_nonneg (neg_nonneg.mpr ha.2) h₁) hc
    rw [neg_mul,neg_neg] at hb
    rw [hs]
    omega

theorem squaring_cap7 {d : ℤ} (hd : 0 < d) (v : ℕ → ℤ)
    (h₀ : 0 ≤ v 0 ∧ v 0 ≤ d)
    (hs : ∀ j, v (j+1) = v j*v j/d) (n : ℕ) : 0 ≤ v n ∧ v n ≤ d := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    rw [hs]
    exact product_cap7 hd ih ih

end Wits.Gaussian.V14.Phase
