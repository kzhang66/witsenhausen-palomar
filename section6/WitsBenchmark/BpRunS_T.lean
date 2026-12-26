/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpS0
public import WitsBenchmark.BpS1
public import WitsBenchmark.BpS2
public import WitsBenchmark.BpS3
public import WitsBenchmark.BpS4
public import WitsBenchmark.BpS5
public import WitsBenchmark.BpS6
public import WitsBenchmark.BpChain

@[expose] public section

/-! The two tests at the pin from the seven phases. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
set_option Elab.async false
noncomputable section
namespace Bp.S
open Wits.Gaussian.V13.FixedPath
open Wits.Gaussian.V14.Phase (τ7)
def F : Fin 7 → ℤ := ![S0.F,S1.F,S2.F,S3.F,S4.F,S5.F,S6.F]
def csA : Fin 7 → List ℕ := ![S0.cs,S1.cs,S2.cs,S3.cs,S4.cs,S5.cs,S6.cs]
def gsA : Fin 7 → List (List ℕ) := ![S0.gs,S1.gs,S2.gs,S3.gs,S4.gs,S5.gs,S6.gs]
def esA : Fin 7 → List (List ℕ) := ![S0.es,S1.es,S2.es,S3.es,S4.es,S5.es,S6.es]
theorem got_all : ∀ n, Got (τ7 n) qs48 zs50 (csA n) zr (gsA n) (esA n) := by
  intro n
  fin_cases n
  · exact S0.got
  · exact S1.got
  · exact S2.got
  · exact S3.got
  · exact S4.got
  · exact S5.got
  · exact S6.got
theorem frc_all : ∀ n, |val430 (force430 (τ7 n))-(F n:ℝ)/2^100| ≤ 2.5e-23 := by
  intro n
  fin_cases n
  · exact S0.frc
  · exact S1.frc
  · exact S2.frc
  · exact S3.frc
  · exact S4.frc
  · exact S5.frc
  · exact S6.frc
theorem ftest : FTest F := by decide +kernel
theorem rtest : RTest S3.cs gsA esA := by decide +kernel
/-- what the later proof uses of the seven phases -/
theorem facts : PhaseFacts := ⟨(force_test frc_all ftest).1,residual_test got_all (force_test frc_all ftest).2 rtest⟩
end Bp.S

