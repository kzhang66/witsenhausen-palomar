/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpEight
public import WitsBenchmark.BpRunS_T
public import WitsBenchmark.BpRunO
public import WitsBenchmark.CP57Round_T_M

@[expose] public section

/-! The panel price from the seven phases near the pin and the eight outer phases; the statement is that of `sharp_panel`. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
set_option Elab.async false
noncomputable section
namespace Bp.O
open Wits.Gaussian.V13.FixedPath
open Wits.Gaussian.V14.Inward.Reach.Joint PanelEight
def ZTest (F y : ℤ) : Prop := |F*10^36-y*2^100| * 10^23 ≤ 2^100*10^36
instance (F y : ℤ) : Decidable (ZTest F y) := by unfold ZTest;infer_instance
theorem inner_codes8 : ∀ j : Fin 11, ¬j.val < 8 → grid j*3 = 1750*((row j).val-3) ∧ ZTest (Bp.S.F (row j)) (sample j) := by decide +kernel
theorem inner : Inner := by
  constructor
  · intro j hj
    obtain ⟨hg,he⟩ := inner_codes8 j hj
    have hg' : (grid j:ℝ)*3 = 1750*(((row j).val:ℝ)-3) := by exact_mod_cast hg
    have hs : sweep (sample7 (row j)) = pinned+0.00026*arg j := by
      unfold sweep sample7 arg
      linarith only [hg']
    have ht := sweep_range (sample_radius (row j))
    have hf := PinAccuracy.force430_refined ht (PinAccuracy.phase_grid_exact ht)
    have hm := truncForce_error ht
    have hr := Bp.S.frc_all (row j)
    rw [show Wits.Gaussian.V14.Phase.τ7 (row j) = sweep (sample7 (row j)) from rfl] at hr
    have q : |(Bp.S.F (row j):ℝ)*10^36-sample j*2^100| * 10^23 ≤ 2^100*10^36 := by exact_mod_cast he
    have q2 : |(Bp.S.F (row j):ℝ)/2^100-obs j| ≤ 1e-23 := by
      rw [obs,show (Bp.S.F (row j):ℝ)/2^100-(sample j:ℝ)/10^36 = ((Bp.S.F (row j):ℝ)*10^36-sample j*2^100)/(2^100*10^36) by (field_simp;(try ring)),abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^100*10^36),div_le_iff₀ (by positivity)]
      generalize |(Bp.S.F (row j):ℝ)*10^36-sample j*2^100| = A at q ⊢
      norm_num at q ⊢
      linarith
    rw [←hs]
    have a := abs_lt.mp hf
    have b := abs_le.mp hm
    have c := abs_le.mp hr
    have d := abs_le.mp q2
    rw [abs_le]
    constructor <;> norm_num at a b c d ⊢ <;> linarith [a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2]
  · have ht : |pinned-pinned| ≤ 0.000000035 := by norm_num
    have hf := PinAccuracy.force430_refined ht (PinAccuracy.phase_grid_exact ht)
    have hr := Bp.S.frc_all 3
    rw [Bp.S.center] at hr
    have h1 : |Bp.S.F 3| ≤ 50000000 := Bp.S.ftest.1
    have h2 : |(Bp.S.F 3:ℝ)| ≤ 50000000 := by exact_mod_cast h1
    have h3 : |(Bp.S.F 3:ℝ)/2^100| ≤ 4e-23 := by
      rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^100),div_le_iff₀ (by positivity)]
      exact h2.trans (by norm_num)
    have a := abs_lt.mp hf
    have c := abs_le.mp hr
    have d := abs_le.mp h3
    rw [abs_le]
    constructor <;> norm_num at a c d ⊢ <;> linarith [a.1,a.2,c.1,c.2,d.1,d.2]
theorem panel : PanelPrice := p_price8 inner check8
end Bp.O
