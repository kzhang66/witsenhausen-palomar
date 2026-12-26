/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowDerivative

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11

variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}
structure Joined (C : Fin (n+1) → Cell) : Prop where
  start : (C 0).vl = 0
  stop : (C (Fin.last n)).vr = 0
  meet : ∀ k : Fin n, (C k.castSucc).r = (C k.succ).l
  speed : ∀ k : Fin n, (C k.castSucc).vr = (C k.succ).vl

theorem common_cut (h : Joined C) (k : Fin n) (t : ℝ) :
    right (C k.castSucc) t = left (C k.succ) t := by
  rw [right,left,h.meet k,h.speed k]

theorem join_sum (h : Joined C) (u : Fin (n+1) → ℝ → ℝ) (t : ℝ) :
    (∑ i, ((C i).vr*u i (right (C i) t)-(C i).vl*u i (left (C i) t))) =
    ∑ k : Fin n, (C k.succ).vl *
      (u k.castSucc (left (C k.succ) t)-u k.succ (left (C k.succ) t)) := by
  rw [Finset.sum_sub_distrib,Fin.sum_univ_castSucc,
    Fin.sum_univ_succ (fun i => (C i).vl*u i (left (C i) t)),
    h.start,h.stop,zero_mul,zero_mul,zero_add,add_zero,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [common_cut h,h.speed,mul_sub]

def jump (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K t : ℝ) (k : Fin n) :=
  let x := left (C k.succ) t
  rowPrice K (postAt C f t) x (val (C k.castSucc) t x) -
    rowPrice K (postAt C f t) x (val (C k.succ) t x)

theorem cut_variation (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (K : ℝ) :
    HasDerivAt (fitted C f K)
      ((∑ i, ∫ x in left (C i) t..right (C i) t, withinCell C f K t i x) +
        ∑ k : Fin n, f (left (C k.succ) t)*(C k.succ).vl*jump C f K t k) t := by
  have he : (∑ i, singleChange C f K t i) =
      (∑ i, ∫ x in left (C i) t..right (C i) t, withinCell C f K t i x) +
        ∑ k : Fin n, f (left (C k.succ) t)*(C k.succ).vl*jump C f K t k := by
    simp only [singleChange,add_sub_assoc,Finset.sum_add_distrib]
    rw [join_sum h (atBoundary C f K t) t]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by unfold atBoundary jump;ring
  rw [←he]
  exact moving_first_variation hf hp hs K

end Wits.Gaussian.V13.Flow
