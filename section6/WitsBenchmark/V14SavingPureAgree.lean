/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureAssess
public import WitsBenchmark.V14SavingPureBase

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000
set_option maxHeartbeats 290000000
set_option Elab.async false

def Valid (a b : Nat) : Prop :=
  let w := weight (a*14+b)
  let c : Int := w*(2^1012:Nat)
  w = 0 ∨ (Pure.feeCode (a+53) (b+18) = c ∧ Pure.codeOK c (b+18))

instance (a b : Nat) : Decidable (Valid a b) := by unfold Valid; infer_instance

def line (a : Nat) := ∀ b : Fin 14, Valid a b.val
instance (a : Nat) : Decidable (line a) := by unfold line;infer_instance

theorem line0 : line 0 := by decide +kernel
theorem line1 : line 1 := by decide +kernel
theorem line2 : line 2 := by decide +kernel
theorem line3 : line 3 := by decide +kernel
theorem line4 : line 4 := by decide +kernel
theorem line5 : line 5 := by decide +kernel
theorem line6 : line 6 := by decide +kernel
theorem line7 : line 7 := by decide +kernel
theorem line8 : line 8 := by decide +kernel
theorem line9 : line 9 := by decide +kernel

theorem all_lines (a b : Nat) (ha : a < 10) (hb : b < 14) : Valid a b := by
  have h : line a := by
    by_cases h : a = 0
    · rw [h];exact line0
    by_cases h : a = 1
    · rw [h];exact line1
    by_cases h : a = 2
    · rw [h];exact line2
    by_cases h : a = 3
    · rw [h];exact line3
    by_cases h : a = 4
    · rw [h];exact line4
    by_cases h : a = 5
    · rw [h];exact line5
    by_cases h : a = 6
    · rw [h];exact line6
    by_cases h : a = 7
    · rw [h];exact line7
    by_cases h : a = 8
    · rw [h];exact line8
    rw [show a=9 by omega]
    exact line9
  exact h ⟨b,hb⟩

end Wits.Gaussian.V14.Saving.Hard.Price
