/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferZZValues
public import WitsBenchmark.V14InlineTransferZZTested
public import WitsBenchmark.V14InlineTransferZSpeedChart
public import WitsBenchmark.V14InlineTransferXLift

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
def index (k : Fin 4) : Fin 7 := ![6,5,5,6] k
def face (k : Fin 4) : Bool := ![false,false,true,true] k
def continuationAt (k : Fin 4) (x : ℝ) :=
  (sign (face k):ℝ)*continued94 (ref (index k)) ((sign (face k):ℝ)*x)

theorem row_eq : ∀ k, cell (index k) (face k) = LiftCost.row k := by decide +kernel
theorem check_zone : ∀ k,
    (start (index k) (face k) ≤ sign (face k)*L (LiftCost.row k).castSucc-pad ∧
      sign (face k)*L (LiftCost.row k).succ+pad ≤ stop (index k) (face k) ∧
      face k = true) ∨
    (start (index k) (face k) ≤ sign (face k)*L (LiftCost.row k).succ-pad ∧
      sign (face k)*L (LiftCost.row k).castSucc+pad ≤ stop (index k) (face k) ∧
      face k = false) := by decide +kernel

variable {k : Fin 4} {θ x : ℝ}
theorem zone (hx : refcut phase (LiftCost.row k).castSucc-0.0021 ≤ x)
    (hy : x ≤ refcut phase (LiftCost.row k).succ+0.0021) :
    (sign (face k):ℝ)*x ∈ support (index k) (face k) := by
  rw [←phase_cut,show (0.0021:ℝ) = (pad:ℝ)/X by norm_num [pad,X],←sub_div,div_le_iff₀ X_pos] at hx
  rw [←phase_cut,show (0.0021:ℝ) = (pad:ℝ)/X by norm_num [pad,X],←add_div,le_div_iff₀ X_pos] at hy
  rw [support,mem_Icc,div_le_iff₀ X_pos,le_div_iff₀ X_pos]
  rcases check_zone k with ⟨hl,hr,ht⟩|⟨hl,hr,ht⟩ <;>
    have h₁ := (Int.cast_le (R:=ℝ)).mpr hl <;>
    have h₂ := (Int.cast_le (R:=ℝ)).mpr hr <;>
    rw [ht] at h₁ h₂ ⊢ <;> norm_num only [sign,Bool.false_eq_true,if_false,if_true,
      Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_one] at h₁ h₂ ⊢ <;>
    constructor <;> linarith only [hx,hy,h₁,h₂]

theorem zone_error (hθ : |θ-phase| ≤ 3.45e-8)
    (hx : refcut phase (LiftCost.row k).castSucc-0.0021 ≤ x)
    (hy : x ≤ refcut phase (LiftCost.row k).succ+0.0021) :
    |localPoly cells (argument θ) (refcut θ) (LiftCost.row k) x - continuationAt k x| ≤ 1.2e-7 := by
  have h := tested _ _ (zone hx hy) (all_rows _ _)
  have hs : (sign (face k):ℝ)*(sign (face k):ℝ) = 1 := by
    cases face k <;> norm_num [sign]
  have he : |(sign (face k):ℝ)| = 1 := by cases face k <;> norm_num [sign]
  rw [←mul_assoc,hs,one_mul,row_eq] at h
  have hc : (cost (index k):ℝ)/Y ≤ 7e-8 := by
    rw [div_le_iff₀ Y_pos]
    apply le_trans ((Int.cast_le (R:=ℝ)).mpr (ranges (index k) (face k)).2.2.2.2)
    norm_num [Y]
  have hd := mul_lt_mul_of_pos_left h (show 0 < |(sign (face k):ℝ)| by rw [he];norm_num)
  rw [←abs_mul,mul_sub,←mul_assoc,hs,one_mul,he,one_mul] at hd
  unfold continuationAt
  refine (abs_sub_le _ _ _).trans (le_trans
    (add_le_add (Speed.physical_speed _ hθ hx hy) hd.le) ?_)
  linarith only [hc,hθ]

end Rebase
end Wits.Gaussian.V14.InlineTransfer
