/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterArc_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

def aux : ℕ → ℝ → ℝ
  | 0,_ => 0
  | 1,_ => 1
  | k+2,x => 2*x*aux (k+1) x - aux k x

theorem aux_identity (k : ℕ) (x : ℝ) : cheb (k+1) x = x*aux (k+1) x - aux k x := by
  induction k using Nat.twoStepInduction with
  | zero => simp [cheb,aux]
  | one => simp [cheb,aux];ring
  | more k h₀ h₁ =>
    have ha (i : ℕ) : aux (i+2) x = 2*x*aux (i+1) x - aux i x := by rw [aux]
    rw [recur (k+1),h₀,h₁,ha (k+1),ha k]
    ring

theorem aux_major {x y : ℝ} (hy : 1 ≤ y) (hx : |x| ≤ y) (k : ℕ) :
    |aux k x| ≤ (k:ℝ)*cheb k y := by
  induction k using Nat.twoStepInduction with
  | zero => simp [aux]
  | one => simpa [aux] using (cheb_progress hy 1).1
  | more k h₀ _ =>
    have hh : aux (k+2) x = aux k x + 2*cheb (k+1) x := by
      rw [aux,aux_identity];ring
    rw [hh]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    push_cast
    have hv := (cheb_progress hy (k+1)).2
    have ht := mul_le_mul_of_nonneg_left ((cheb_progress hy k).2.trans hv) (Nat.cast_nonneg k)
    linarith only [h₀,ht,hv,cheb_majorant hy hx (k+1)]

theorem cheb_derivative (k : ℕ) (x : ℝ) :
    HasDerivAt (cheb k) ((k:ℝ)*aux k x) x := by
  induction k using Nat.twoStepInduction with
  | zero => simpa [cheb] using hasDerivAt_const x (1:ℝ)
  | one => simpa [cheb,aux] using hasDerivAt_id' x
  | more k h₀ h₁ =>
    rw [show cheb (k+2) = fun y => 2*y*cheb (k+1) y-cheb k y from funext (recur k)]
    convert (((hasDerivAt_id' x).const_mul 2).mul h₁).sub h₀ using 1
    rw [aux,aux_identity]
    push_cast
    ring

def slope (k : ℕ) (C : List ℤ) (x : ℝ) : ℝ :=
  match C with
  | [] => 0
  | c::cs => k*aux k x * ordinate c + slope (k+1) cs x

def charge (a : Axis) (k : ℕ) (C : List ℤ) : ℕ :=
  match C with
  | [] => 0
  | c::cs => k*k*a.weight k*c.natAbs + charge a (k+1) cs

theorem evaluate_derivative (k : ℕ) (C : List ℤ) (x : ℝ) :
    HasDerivAt (fun y => evaluate y ordinate k C) (slope k C x) x := by
  induction C generalizing k with
  | nil => exact hasDerivAt_const _ _
  | cons c C ih => exact ((cheb_derivative k x).mul_const (ordinate c)).add (ih (k+1))

theorem slope_bound {a : Axis} {k : ℕ} {C : List ℤ} {x : ℝ}
    (hd : 0 < a.d) (ha : 1 ≤ a.value) (hx : |x| ≤ a.value)
    (hn : C.length+k ≤ a.depth+1) :
    |slope k C x| ≤ (charge a k C:ℝ)/((a.scale*scale:ℕ):ℝ) := by
  induction C generalizing k with
  | nil => simp [slope,charge]
  | cons c C ih =>
    simp only [List.length_cons] at hn
    rw [slope,charge,Nat.cast_add,add_div]
    apply (abs_add_le _ _).trans
    refine add_le_add ?_ (ih (by omega))
    have hi := Axis.bound hd ha (x:=a.value) (by rw [abs_of_nonneg (zero_le_one.trans ha)])
      (k:=k) (by omega)
    rw [abs_of_nonneg (zero_le_one.trans (cheb_progress ha k).1)] at hi
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    have hu := (aux_major ha hx k).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k))
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k))
      (ordinate_le c) (abs_nonneg _) (by positivity)).trans_eq
    push_cast
    ring

end Wits.Gaussian.V14.Outer
