/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowAlong

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11

variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

def gRow (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K t v q : ℝ) :=
  K*q - ∫ y, D (postAt C f t y) y (v+t*q)*Hrow C f y q t
def bRow (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K t x v q : ℝ) :=
  K*(v+t*q-x)*q - ∫ y, E (postAt C f t y) y (v+t*q)*Hrow C f y q t

theorem shift_D (h : Joined C) (f : ℝ → ℝ) (v q a K : ℝ) :
    gRow C f K a v q = K*q - ∫ z, rowII C f v q a z := by
  rw [gRow,←integral_add_left_eq_self _ (v+a*q)]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [rowII,numerator_eq h,pair_gap,show v+z+a*q = v+a*q+z by ring]
  simp only [D,add_sub_cancel_left]

theorem shift_E (h : Joined C) (f : ℝ → ℝ) (x v q a K : ℝ) :
    bRow C f K a x v q = K*(v+a*q-x)*q - ∫ z, valueII C f v q a z := by
  rw [bRow,←integral_add_left_eq_self _ (v+a*q)]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [valueII,numerator_eq h,pair_gap,show v+z+a*q = v+a*q+z by ring]
  simp only [E,add_sub_cancel_left]

theorem moving_gradient (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ j, left (C j) t < right (C j) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K x v q : ℝ) :
    HasDerivAt (fun a => rowSlope K (postAt C f a) x (v+a*q))
      (gRow C f K t v q) t ∧
    HasDerivAt (fun a => rowPrice K (postAt C f a) x (v+a*q))
      (2*bRow C f K t x v q) t := by
  rw [shift_D h,shift_E h]
  exact fixed_point hf hp hs hc K x v q

end Wits.Gaussian.V13.Flow
