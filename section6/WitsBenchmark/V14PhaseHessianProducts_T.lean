/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14PhaseHessianQuotient
public import WitsBenchmark.V14PhaseHessianEngine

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


open Engine
variable {a b : Parts}

theorem positive_product (x y : ℝ) :
    max (x*y) 0 = max x 0*max y 0 + max (-x) 0*max (-y) 0 := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · simp [max_eq_left hx,max_eq_left hy,max_eq_left (mul_nonneg hx hy),
      max_eq_right (neg_nonpos.mpr hx),max_eq_right (neg_nonpos.mpr hy)]
  · simp [max_eq_left hx,max_eq_right hy,max_eq_right (mul_nonpos_of_nonneg_of_nonpos hx hy),
      max_eq_right (neg_nonpos.mpr hx)]
  · simp [max_eq_right hx,max_eq_left hy,max_eq_right (mul_nonpos_of_nonpos_of_nonneg hx hy),
      max_eq_right (neg_nonpos.mpr hy)]
  simp [max_eq_right hx,max_eq_right hy,max_eq_left (mul_nonneg_of_nonpos_of_nonpos hx hy),
    max_eq_left (neg_nonneg.mpr hx),max_eq_left (neg_nonneg.mpr hy)]

theorem negative_product (x y : ℝ) :
    max (-(x*y)) 0 = max x 0*max (-y) 0 + max (-x) 0*max y 0 := by
  rw [← mul_neg,positive_product,neg_neg]

theorem multiply (ha : captures a x) (hb : captures b y) :
    captures (partsProduct a b) (x*y) := by
  have raw (m n : Nat) : Nat.mul m n = m*n := rfl
  have plus (m n : Nat) : Nat.add m n = m+n := rfl
  have pos (z : ℝ) : 0 ≤ max z 0 := le_max_right _ _
  constructor <;> simp only [partsProduct,raw,plus,Nat.cast_add,Nat.cast_mul,
    positive_product,negative_product]
  · exact add_le_add (mul_le_mul ha.lowP hb.lowP (Nat.cast_nonneg _) (pos _))
      (mul_le_mul ha.lowN hb.lowN (Nat.cast_nonneg _) (pos _))
  · exact add_le_add (mul_le_mul ha.highP hb.highP (pos _) (Nat.cast_nonneg _))
      (mul_le_mul ha.highN hb.highN (pos _) (Nat.cast_nonneg _))
  · exact add_le_add (mul_le_mul ha.lowP hb.lowN (Nat.cast_nonneg _) (pos _))
      (mul_le_mul ha.lowN hb.lowP (Nat.cast_nonneg _) (pos _))
  exact add_le_add (mul_le_mul ha.highP hb.highN (pos _) (Nat.cast_nonneg _))
    (mul_le_mul ha.highN hb.highP (pos _) (Nat.cast_nonneg _))

theorem capture_diff (ha : bounds a x) (hb : bounds b y) :
    captures (Engine.diff a b) (x-y) :=
  normalize_bounds (bounds_sub ha hb)


theorem upper_bound (ha : captures a x) : |x| ≤ Engine.upper a := by
  rw [Engine.upper,show Nat.max a.ln a.hp = max a.ln a.hp by rfl,Nat.cast_max]
  exact abs_le.mpr
    ⟨neg_le.mp (((le_max_left _ _).trans ha.highN).trans (le_max_left _ _)),
      ((le_max_left _ _).trans ha.highP).trans (le_max_right _ _)⟩

end Hessian
end Wits.Gaussian.V14.Phase
