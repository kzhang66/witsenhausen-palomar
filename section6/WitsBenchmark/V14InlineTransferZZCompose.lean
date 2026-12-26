/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferZSpeedBasis_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Outer
namespace Rebase

structure Map where
  a : ℤ
  b : ℤ
  d : ℤ

def point (m : Map) (x : ℝ) := ((m.a:ℝ)+(m.b:ℝ)*x)/(m.d:ℝ)
def walk (m : Map) : List ℤ → List ℤ × List ℤ
  | [] => ([],[])
  | c::cs =>
    let r := walk m cs
    (mix 1 1 [c*m.d^(cs.length+1)]
      (mix 1 (-m.d) (transform m.a m.b r.1) r.2), r.1.map (fun v => m.d*v))
def full (m : Map) (cs : List ℤ) :=
  let r := walk m cs
  mix (2*m.d) (-1) r.1 (transform m.a m.b r.2)
def units (m : Map) (cs : List ℤ) := 2*m.d^(cs.length+1)
def prev : ℕ → ℝ → ℝ
  | 0,x => x
  | k+1,x => cheb k x

theorem next (k : ℕ) (x : ℝ) : cheb (k+1) x = 2*x*cheb k x-prev k x := by
  cases k with
  | zero => change x = 2*x*1-x;ring
  | succ k => rw [recur,prev]

variable (m : Map) (x : ℝ) (cs : List ℤ)

theorem walk_eq (hd : 0 < m.d) (k : ℕ) :
    cheb k (point m x)*val x 0 (walk m cs).1 - prev k (point m x)*val x 0 (walk m cs).2 =
      (m.d:ℝ)^cs.length*val (point m x) k cs := by
  have he : (m.a:ℝ)+(m.b:ℝ)*x = (m.d:ℝ)*point m x := by
    unfold point
    field_simp [show (m.d:ℝ) ≠ 0 by exact_mod_cast hd.ne']
  induction cs generalizing k with
  | nil => simp [walk,nil]
  | cons c cs ih =>
    have h := ih (k+1)
    rw [next,prev] at h
    rw [walk]
    dsimp only
    rw [combine,combine,transform_eq,scalar,cons,cons,nil,List.length_cons]
    push_cast
    rw [he,pow_succ,show cheb 0 x = 1 from rfl]
    linear_combination (m.d:ℝ)*h

theorem full_eq (hd : 0 < m.d) :
    val x 0 (full m cs) = (units m cs:ℝ)*val (point m x) 0 cs := by
  have he : (m.a:ℝ)+(m.b:ℝ)*x = (m.d:ℝ)*point m x := by
    unfold point
    field_simp [show (m.d:ℝ) ≠ 0 by exact_mod_cast hd.ne']
  have h := walk_eq m x cs hd 0
  rw [prev,show cheb 0 (point m x) = 1 from rfl] at h
  rw [full,combine,transform_eq,units]
  push_cast
  rw [he,pow_succ]
  linear_combination 2*(m.d:ℝ)*h

theorem units_pos (hd : 0 < m.d) : 0 < (units m cs:ℝ) := by
  unfold units
  positivity

def residual (n : Map) (ds : List ℤ) (m : Map) (cs : List ℤ) :=
  mix (units m cs) (-units n ds) (full n ds) (full m cs)
theorem max_error {n : Map} {ds : List ℤ} {x : ℝ} (hn : 0 < n.d) (hm : 0 < m.d)
    (hx : |x| ≤ 1) :
    |val (point n x) 0 ds - val (point m x) 0 cs| *
      ((units n ds:ℝ) * (units m cs:ℝ)) ≤ (mass (residual n ds m cs):ℝ) := by
  have hp := mul_pos (units_pos n ds hn) (units_pos m cs hm)
  have hh := abs_le_mass hx 0 (residual n ds m cs)
  rw [residual,combine,full_eq n x ds hn,full_eq m x cs hm,Int.cast_neg] at hh
  rw [← abs_of_pos hp,← abs_mul]
  apply le_trans _ hh
  exact le_of_eq (congrArg abs (by ring))

end Rebase
end Wits.Gaussian.V14.InlineTransfer
