/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14InlineTransferCutSpeed_M

@[expose] public section

/-! ### V14InlineTransferZSpeedBasis -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Outer Local13
namespace Speed
def spot : Axis := ⟨1001,1000,10⟩
def D := spot.scale*(phaseB.scale*Outer.scale)

theorem phase_norm : phaseB.value = 1 := by norm_num [phaseB,Axis.value]
theorem spot_norm : spot.value = 1.001 := by norm_num [spot,Axis.value]
theorem spot_hi : 1 ≤ spot.value := by norm_num [spot_norm]

theorem ellipse_upper {z : ℝ} (hz : |z| ≤ 1.001) (n : ℕ) :
    |cheb n z| ≤ 1.05^n := by
  have hh := cheb_majorant (y:=(1.05+1.05⁻¹)/2) (by norm_num) (hz.trans (by norm_num)) n
  rw [Outer.ellipse (by norm_num : (0:ℝ) < 1.05)] at hh
  have hc : (1:ℝ) ≤ 1.05^n := one_le_pow₀ (by norm_num)
  linarith only [hh,hc,inv_le_one_of_one_le₀ hc]

theorem aux_upper {z : ℝ} (hz : |z| ≤ 1.001) (n : ℕ) :
    |aux n z| ≤ n*1.05^(n-1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [aux]
  | one => simp [aux]
  | more n h₀ _ =>
    have hh : aux (n+2) z = aux n z + 2*cheb (n+1) z := by
      rw [aux,aux_identity];ring
    rw [hh,show n+2-1 = n+1 by omega]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hi := pow_le_pow_right₀ (a:=(1.05:ℝ)) (by norm_num)
      (by omega : n-1 ≤ n+1)
    push_cast
    linarith only [h₀,ellipse_upper hz (n+1),mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg n)]

theorem basis_derivative {z : ℝ} (hz : |z| ≤ 1.001) (n : ℕ) :
    |deriv (cheb n) z| ≤ (n:ℝ)^2*1.05^(n-1) := by
  rw [(cheb_derivative n z).deriv,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (aux_upper hz n) (Nat.cast_nonneg _)

theorem difference {f : ℝ → ℝ} {x y L B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B)
    (hd : ∀ z, DifferentiableAt ℝ f z) (hb : ∀ z, |z| ≤ B → |deriv f z| ≤ L) :
    |f y-f x| ≤ L*|y-x| := by
  have hh (z) (hz : z ∈ Icc (-B) B) : ‖deriv f z‖ ≤ L := by
    rw [Real.norm_eq_abs]
    exact hb _ (abs_le.mpr hz)
  have hi := Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => hd z)
    hh (convex_Icc _ _) (abs_le.mp hx) (abs_le.mp hy)
  simpa only [Real.norm_eq_abs] using hi

theorem gap_cheb {z w : ℝ} (hz : |z| ≤ spot.value) (hw : |w| ≤ spot.value)
    {k : ℕ} (hk : k ≤ spot.depth) :
    |cheb k z-cheb k w| ≤ ((k:ℝ)*k*(spot.weight k:ℝ)/(spot.scale:ℝ))*|z-w| := by
  refine difference hw hz (fun y => (cheb_derivative k y).differentiableAt) ?_
  intro y hy
  have hi := Axis.bound (a:=spot) (by decide) spot_hi
    (x:=spot.value) (by rw [abs_of_nonneg (zero_le_one.trans spot_hi)]) hk
  rw [abs_of_nonneg (zero_le_one.trans (cheb_progress spot_hi k).1)] at hi
  rw [(cheb_derivative k y).deriv,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
    mul_div_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((aux_major spot_hi hy k).trans
    (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k))) (Nat.cast_nonneg _)

theorem gap_curve {t s : ℝ} (ht : |t| ≤ phaseB.value) (hs : |s| ≤ phaseB.value)
    {c : List ℤ} (hc : c.length ≤ phaseB.depth+1) :
    |curve c t-curve c s| ≤ ((charge phaseB 0 c:ℝ)/((phaseB.scale*Outer.scale:ℕ):ℝ))*|t-s| := by
  refine difference hs ht (fun y => (evaluate_derivative 0 c y).differentiableAt) ?_
  intro y hy
  rw [show deriv (curve c) y = slope 0 c y from (evaluate_derivative 0 c y).deriv]
  exact slope_bound (by decide) phase_norm.ge hy hc

theorem value_curve {t : ℝ} (ht : |t| ≤ phaseB.value)
    {c : List ℤ} (hc : c.length ≤ phaseB.depth+1) :
    |curve c t| ≤ (summed phaseB Int.natAbs 0 c:ℝ)/((phaseB.scale*Outer.scale:ℕ):ℝ) := by
  refine evaluate_bound (by decide) phase_norm.ge ht (fun v _ => ?_) hc
  exact ordinate_le v
end Speed
end Wits.Gaussian.V14.InlineTransfer
end
end

/-! ### V14InlineTransferZZBasis -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Outer
namespace Rebase

def val (x : ℝ) (k : ℕ) := evaluate x (fun z : ℤ => (z:ℝ)) k
def mix (a b : ℤ) : List ℤ → List ℤ → List ℤ
  | [],ys => ys.map (fun v => b*v)
  | xs,[] => xs.map (fun v => a*v)
  | x::xs,y::ys => (a*x+b*y)::mix a b xs ys

def twice (cs : List ℤ) :=
  mix 1 1 (0::cs) (mix 1 1 cs.tail [0,cs.headD 0])

variable (x : ℝ) (k : ℕ) (a b : ℤ) (cs ds : List ℤ)

theorem nil : val x k [] = 0 := rfl
theorem cons (c : ℤ) :
    val x k (c::cs) = cheb k x*(c:ℝ)+val x (k+1) cs := rfl

theorem scalar : val x k (cs.map fun t => a*t) = (a:ℝ)*val x k cs := by
  induction cs generalizing k with
  | nil => simp [nil]
  | cons c cs ih => rw [List.map_cons,cons,cons,ih,Int.cast_mul];ring

theorem combine : val x k (mix a b cs ds) = (a:ℝ)*val x k cs + (b:ℝ)*val x k ds := by
  induction cs generalizing k ds with
  | nil => simp [mix,nil,scalar]
  | cons c cs ih =>
    cases ds with
    | nil => rw [mix,scalar,nil,mul_zero,add_zero];simp
    | cons d ds => rw [mix,cons,cons x k cs c,cons x k ds d,ih];push_cast;ring

theorem shift :
    val x (k+2) cs + val x k cs = 2*x*val x (k+1) cs := by
  induction cs generalizing k with
  | nil => simp [nil]
  | cons c cs ih =>
    rw [cons,cons,cons,recur]
    have hh := ih (k+1)
    linarith only [hh]

theorem double : val x 0 (twice cs) = 2*x*val x 0 cs := by
  cases cs with
  | nil => simp [twice,mix,cons,nil]
  | cons c cs =>
    simp only [twice,combine,List.tail_cons,List.headD_cons,cons,nil,Int.cast_one,Int.cast_zero]
    rw [show cheb 0 x = 1 from rfl,show cheb 1 x = x from rfl]
    linarith only [shift x 0 cs]

def transform (a b : ℤ) (cs : List ℤ) := mix (2*a) b cs (twice cs)

theorem transform_eq : val x 0 (transform a b cs) = 2*((a:ℝ)+(b:ℝ)*x)*val x 0 cs := by
  rw [transform,combine,double]
  push_cast
  ring

def mass : List ℤ → ℕ
  | [] => 0
  | c::cs => c.natAbs + mass cs

theorem abs_le_mass {x : ℝ} (hx : |x| ≤ 1) (k : ℕ) (cs : List ℤ) :
    |val x k cs| ≤ (mass cs:ℝ) := by
  induction cs generalizing k with
  | nil => simp [nil,mass]
  | cons c cs ih =>
    rw [cons,mass,Nat.cast_add,Nat.cast_natAbs,Int.cast_abs]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (cheb_bounded k hx)) (ih _)

end Rebase
end Wits.Gaussian.V14.InlineTransfer
end
end
