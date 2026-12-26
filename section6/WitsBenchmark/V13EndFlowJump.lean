/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowState

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

def bCut (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K t : ℝ) (k : Fin n) :=
  let i := k.castSucc
  let j := k.succ
  let x := left (C j) t
  let v := (C j).vl
  K*(val (C j) t x - val (C i) t x)*v +
    bRow C f K t x ((C i).u x) (C i).q - bRow C f K t x ((C j).u x) (C j).q +
    v*(rowSlope K (postAt C f t) x (val (C i) t x) * deriv (C i).u x -
       rowSlope K (postAt C f t) x (val (C j) t x) * deriv (C j).u x)

theorem jump_rate (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K : ℝ) (k : Fin n) :
    HasDerivAt (fun a => jump C f K a k) (2*bCut C f K t k) t := by
  have hd := varying_row h hf hp hs hc K (C k.succ).l (C k.succ).vl
  refine HasDerivAt.congr_deriv ((hd k.castSucc).sub (hd k.succ)) ?_
  unfold bCut left
  dsimp only
  ring

theorem half_rate (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K : ℝ) (k : Fin n) :
    deriv (fun a => jump C f K a k) t/2 = bCut C f K t k := by
  rw [(jump_rate h hf hp hs hc K k).deriv]
  ring

end Wits.Gaussian.V13.Flow
