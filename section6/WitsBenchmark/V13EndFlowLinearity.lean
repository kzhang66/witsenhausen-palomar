/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowCombine

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

def slopeRate (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K t : ℝ) (w : Direction n)
    (i : Fin (n+1)) (x : ℝ) :=
  K*w.1 i - ∫ z, rD C f t w i (val (C i) t x) z

def priceRate (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K t : ℝ) (w : Direction n)
    (i : Fin (n+1)) (x : ℝ) :=
  K*(val (C i) t x-x)*w.1 i - ∫ z, rE C f t w i (val (C i) t x) z

theorem same_rates (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K t : ℝ) (i : Fin (n+1)) (x : ℝ) :
    slopeRate C f K t (speed C) i x = gRow C f K t ((C i).u x) (C i).q ∧
    priceRate C f K t (speed C) i x = bRow C f K t x ((C i).u x) (C i).q := by
  constructor
  · rw [gRow,←integral_add_left_eq_self _ (val (C i) t x)]
    simp only [slopeRate,rD,actual_rel];rfl
  · rw [bRow,←integral_add_left_eq_self _ (val (C i) t x)]
    simp only [priceRate,rE,actual_rel];rfl

theorem row_linear (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (hc : ∀ i, ContDiff ℝ 1 (C i).u)
    (K : ℝ) (w u : Direction n) (a b : ℝ) (i : Fin (n+1)) (x : ℝ) :
    slopeRate C f K t (a • w + b • u) i x =
      a*slopeRate C f K t w i x + b*slopeRate C f K t u i x ∧
    priceRate C f K t (a • w + b • u) i x =
      a*priceRate C f K t w i x + b*priceRate C f K t u i x := by
  have hu := rate_int h hf hp hs hc u i (val (C i) t x)
  have hw := rate_int h hf hp hs hc w i (val (C i) t x)
  simp only [slopeRate,priceRate,Prod.fst_add,Prod.smul_fst,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  constructor
  · rw [integrate_pair (W:=rD C f t (a • w + b • u) i (val (C i) t x)) hw.1 hu.1 a b
      (fun z => by simp only [rD,linear_rel];ring)]
    ring
  · rw [integrate_pair (W:=rE C f t (a • w + b • u) i (val (C i) t x)) hw.2 hu.2 a b
      (fun z => by simp only [rE,linear_rel];ring)]
    ring

def jumpRate (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K t : ℝ) (w : Direction n)
    (k : Fin n) :=
  let i := k.castSucc
  let j := k.succ
  let x := left (C j) t
  K*(val (C j) t x - val (C i) t x)*w.2 k +
    priceRate C f K t w i x - priceRate C f K t w j x +
    w.2 k*(rowSlope K (postAt C f t) x (val (C i) t x) * deriv (C i).u x -
       rowSlope K (postAt C f t) x (val (C j) t x) * deriv (C j).u x)

theorem same_jump (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K t : ℝ) (k : Fin n) :
    jumpRate C f K t (speed C) k = bCut C f K t k := by
  simp only [jumpRate,(same_rates C f K t _ _).2];rfl

theorem jump_linear (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (hc : ∀ i, ContDiff ℝ 1 (C i).u)
    (K : ℝ) (w u : Direction n) (a b : ℝ) (k : Fin n) :
    jumpRate C f K t (a • w + b • u) k =
      a*jumpRate C f K t w k + b*jumpRate C f K t u k := by
  simp only [jumpRate,(row_linear h hf hp hs hc K w u a b _ _).2,Prod.snd_add,
    Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end Wits.Gaussian.V13.Flow
