/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowJoin

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

def D (h y u : ℝ) := (1+(u-h)*(y-u))*gauss (y-u)
def E (h y u : ℝ) := (u-h)*gauss (y-u)

theorem follow (C : ι → Cell) (f : ℝ → ℝ) (q y t : ℝ) :
    receiver C f y q t = postAt C f t (y+t*q) ∧
    total C f y q t = total C f (y+t*q) 0 t := by
  simp only [postAt,receiver,linear,slab,inside,density,zed,total,mul_zero,add_zero,and_self]

theorem identify_D (c : Cell) (f : ℝ → ℝ) (q y t b : ℝ) :
    slab c (score c f y q b) t =
    ∫ x in left c t..right c t, D b (y+t*q) (val c t x)*f x := by
  apply intervalIntegral.integral_congr
  intro x _
  simp only [score,density,zed,D,mul_assoc]

theorem identify_E (c : Cell) (f : ℝ → ℝ) (q y t b x : ℝ) :
    inside c f y q b t x = E b (y+t*q) (val c t x)*f x := by
  simp only [inside,density,zed,E,mul_assoc]

variable {n : ℕ} {B : Fin (n+1) → Cell}
def jumpE (B : Fin (n+1) → Cell) (y b t : ℝ) (k : Fin n) :=
  let x := left (B k.succ) t
  E b y (val (B k.castSucc) t x) - E b y (val (B k.succ) t x)

def Hrow (B : Fin (n+1) → Cell) (f : ℝ → ℝ) (y q t : ℝ) :=
  let b := postAt B f t y
  ((∑ j, ((B j).q-q)*(∫ x in left (B j) t..right (B j) t,
      D b y (val (B j) t x)*f x)) +
   ∑ k : Fin n, (B k.succ).vl*f (left (B k.succ) t)*jumpE B y b t k) /
    total B f y 0 t

theorem numerator_eq (h : Joined B) (f : ℝ → ℝ) (y q t : ℝ) :
    H B f y q t = Hrow B f (y+t*q) q t := by
  let b := postAt B f t (y+t*q)
  rw [H,(follow B f q y t).1,(follow B f q y t).2]
  unfold Hrow
  dsimp only
  congr 1
  rw [numerator,Finset.sum_add_distrib]
  simp_rw [identify_D]
  congr 1
  simp only [traceTerm]
  rw [join_sum h (fun j x => inside (B j) f y q b t x) t]
  exact Finset.sum_congr rfl fun k _ => by rw [identify_E,identify_E];unfold jumpE b;ring

theorem material (h : Joined B) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (B i) t < right (B i) t) (y q : ℝ) :
    HasDerivAt (fun a => postAt B f a (y+a*q) - a*q)
      (Hrow B f (y+t*q) q t) t := by
  rw [←numerator_eq h]
  exact (receiver_relative B hf y q t (strictly_positive B hf hp y q t hs).ne'
    ).congr_of_eventuallyEq (.of_forall fun a => by simp only [(follow B f q y a).1])

end Wits.Gaussian.V13.Flow
