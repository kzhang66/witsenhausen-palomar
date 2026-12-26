/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferZZGeometry_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Outer Local13 Debit Rows.Thirteen
namespace Rebase

theorem poly_ref (cs : List ℤ) (k : ℕ) (x : ℝ) :
    val x k cs / (Y:ℝ) = evaluate x id k (cs.map fun z : ℤ => (z:ℝ)/Y) := by
  induction cs generalizing k with
  | nil => simp [nil,evaluate]
  | cons c cs ih =>
    rw [cons,List.map_cons,evaluate,←ih,add_div,mul_div_assoc];rfl

theorem poly_arc (C : Outer.Polynomial) (k : ℕ) (b : Bool) (x : ℝ) :
    val x k (C.map fun c => sign b*packed₀ c*(Y / (Outer.scale:ℤ))) / (Y:ℝ) =
      (sign b:ℝ)*evaluate x (evaluate (argument phase) ordinate 0) k C := by
  have h (c : List ℤ) : evaluate (argument phase) ordinate 0 c =
      (packed₀ c:ℝ)/(Outer.scale:ℝ) := by
    rw [show argument phase = 0 by norm_num [argument,phase],packed_value]
    simp [cheb,ordinate]
  induction C generalizing k with
  | nil => simp [nil,evaluate]
  | cons c C ih =>
    rw [List.map_cons,cons,evaluate,add_div,ih,h]
    have hc : Y / (Outer.scale:ℤ) = 125*10^47 := by decide +kernel
    rw [hc]
    norm_num [Y,Outer.scale]
    ring

variable (i : Fin 7) (b : Bool) (x : ℝ)

theorem ref_at : val (point (refMap i b) (argument0 i b x)) 0 (digits i)/(Y:ℝ) =
    continued94 (ref i) x := by
  rw [poly_ref,ref_change,continued94,←reference i]
  fin_cases i <;> rfl
theorem arc_at : val (point (arcMap i b) (argument0 i b x)) 0 (coeff i b)/(Y:ℝ) =
    (sign b:ℝ)*localPoly cells (argument phase) (refcut phase) (cell i b) ((sign b:ℝ)*x) := by
  rw [coeff,poly_arc,arc_change]
  rfl

theorem tested {x : ℝ} (hx : x ∈ support i b) (h : validate i b = true) :
    |(sign b:ℝ)*localPoly cells (argument phase) (refcut phase) (cell i b) ((sign b:ℝ)*x) -
      continued94 (ref i) x| < (cost i:ℝ)/Y := by
  obtain ⟨hr,ha,_⟩ := ranges i b
  have hu := mul_pos (units_pos (arcMap i b) (coeff i b) ha)
    (units_pos (refMap i b) (digits i) hr)
  have hh := max_error (refMap i b) (digits i) (ds:=coeff i b) ha hr (support_chart i b hx)
  rw [←arc_at,←ref_at,←sub_div,abs_div,abs_of_pos Y_pos,div_lt_div_iff_of_pos_right Y_pos]
  apply (mul_lt_mul_iff_of_pos_right hu).mp
  apply hh.trans_lt
  rw [←mul_assoc]
  exact_mod_cast of_decide_eq_true h

theorem cos_eq {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) :
    cheb n x = Real.cos ((n:ℝ)*Real.arccos x) := by
  have hc := Real.cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simpa [cheb] using hc.symm
  | more n h₀ h₁ =>
    rw [recur,h₀,h₁]
    have h := Real.cos_add_cos ((n+2:ℕ)*Real.arccos x) ((n:ℝ)*Real.arccos x)
    push_cast at h ⊢
    rw [show (((n:ℝ)+2)*Real.arccos x+n*Real.arccos x)/2 =
        ((n:ℝ)+1)*Real.arccos x by ring,
      show (((n:ℝ)+2)*Real.arccos x-n*Real.arccos x)/2 = Real.arccos x by ring,hc] at h
    linarith only [h]

theorem continuation {p : Reference.Piece} {x : ℝ} (hx : x ∈ Ico p.1 p.2.1) :
    continued94 p x = Reference.branch p x := by
  have hp := sub_pos.mpr (hx.1.trans_lt hx.2)
  have hh : |(2*x-p.1-p.2.1)/(p.2.1-p.1)| ≤ 1 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
    constructor <;> linarith only [hx.1,hx.2]
  have he (y : ℝ) (hy : |y| ≤ 1) (n : ℕ) (C : List ℝ) :
      evaluate y id n C = Reference.cheb n C y := by
    induction C generalizing n with
    | nil => rfl
    | cons c cs ih =>
      rw [evaluate,Reference.cheb,cos_eq hy,ih,mul_comm]
      rfl
  exact he _ hh 0 p.2.2

end Rebase
end Wits.Gaussian.V14.InlineTransfer
