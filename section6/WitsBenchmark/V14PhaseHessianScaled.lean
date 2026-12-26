/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseHessianParts

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath
namespace Hessian
open V11 V13.Flow Ellipse
open Reference.Rule (floor_divided)
variable {x a b r t u y z : ℝ}


variable {A B : Parts}

def negRaw (d : Parts) : Parts := ⟨d.hn,d.hp,d.ln,d.lp⟩

theorem bounds_neg (h : bounds A x) : bounds (negRaw A) (-x) := by
  unfold bounds below above at *
  constructor <;> simp only [negRaw] <;> linarith only [h.1,h.2]

theorem bounds_sub (hx : bounds A x) (hy : bounds B y) :
    bounds (addRaw A (negRaw B)) (x-y) := by
  rw [sub_eq_add_neg]
  exact bounds_add hx (bounds_neg hy)

theorem captures_neg (h : captures A x) : captures (negRaw A) (-x) := by
  constructor
  · exact h.lowN
  · exact h.highN
  · rw [neg_neg]; exact h.lowP
  rw [neg_neg]; exact h.highP

variable {p q : ℕ}

theorem captures_scale (h : captures A x) (hp : (p:ℝ) ≤ y) (hq : y ≤ (q:ℝ)) :
    captures (scalePositive A p q) (x*y) := by
  have hy := (Nat.cast_nonneg p).trans hp
  have hh (z : ℝ) : max (z*y) 0 = max z 0 * y := by
    rw [max_mul_of_nonneg _ _ hy,zero_mul]
  have raw (m n : Nat) : Nat.mul m n = m*n := rfl
  constructor <;> simp only [scalePositive,raw,Nat.cast_mul,←neg_mul,hh]
  · exact mul_le_mul h.lowP hp (Nat.cast_nonneg _) (le_max_right _ _)
  · exact mul_le_mul h.highP hq hy (Nat.cast_nonneg _)
  · exact mul_le_mul h.lowN hp (Nat.cast_nonneg _) (le_max_right _ _)
  exact mul_le_mul h.highN hq hy (Nat.cast_nonneg _)

theorem bound_product (hx : bounds A x) (hy : bounds B y) :
    bounds (partsProduct (normalized A) (normalized B)) (x*y) :=
  multiply_raw (normalize_bounds hx) (normalize_bounds hy)

def singleton (n : ℕ) : Parts := ⟨n,0,n,0⟩

theorem singleton_bound (n : ℕ) : bounds (singleton n) n := by
  simp [bounds,singleton,below,above]

theorem capture_between {l h : ℕ} (hl : (l:ℝ) ≤ x) (hh : x ≤ (h:ℝ)) :
    captures ⟨l,0,h,0⟩ x := by
  have hx := (Nat.cast_nonneg l).trans hl
  constructor <;> simp only [Nat.cast_zero,max_eq_left hx,max_eq_right (neg_nonpos.mpr hx)]
    <;> first | exact hl | exact hh | exact le_rfl

end Hessian
end Wits.Gaussian.V14.Phase
