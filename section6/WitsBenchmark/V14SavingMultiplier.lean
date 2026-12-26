/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14TrialFloat
public import WitsBenchmark.V14SavingRows

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

set_option maxRecDepth 50000
set_option maxHeartbeats 180000000
set_option Elab.async false

def feeInput (m j : ℕ) : ℤ :=
  let q := add64 (mul64 (m*(one64:ℤ)) (round64 (one64:ℤ) 10)) (-4*one64)
  let k := add64 (round64 (19*(one64:ℤ)) 10) (mul64 (round64 (13*(one64:ℤ)) 100) q)
  round64 (mul64 (-k) literal025 * j) 1
def applyEE (x : ℤ) := repeat64 11 (eeStage (round64 x 2048) 15).1
def feeCode (m j : ℕ) := applyEE (feeInput m j)
def codeOK (c : ℤ) (j : ℕ) : Prop :=
  (one64:ℤ) < 16*c ∧ c < one64 ∧
    (one64:ℤ)*1024000^512 < c*(1024000+137*(j:ℤ))^512
instance (c : ℤ) (j : ℕ) : Decidable (codeOK c j) := by unfold codeOK; infer_instance

def validFee (m j : ℕ) : Prop :=
  |feeInput m j| < 250*(one64:ℤ) ∧ codeOK (feeCode m j) j
instance (m j : ℕ) : Decidable (validFee m j) := by unfold validFee; infer_instance

def binInput (j : ℤ) := round64 (round64 (35*(one64:ℤ)) 100*j) 1
def binCode (j : ℤ) := applyEE (binInput j)
def validBin (j : ℤ) : Prop :=
  |binInput j| < 250*(one64:ℤ) ∧ 0 < binCode j ∧ binCode j < 17*(one64:ℤ)
instance (j : ℤ) : Decidable (validBin j) := by unfold validBin; infer_instance

def gapIndex (i : Fin 46) : ℕ := if i.val < 22 then 35+i.val else 58+2*(i.val-22)

theorem coefficients :
    round64 (one64:ℤ) 10 = 7205759403792794*((2^1018:ℕ):ℤ) ∧
    round64 (19*(one64:ℤ)) 10 = 8556839292003942*((2^1022:ℕ):ℤ) ∧
    round64 (13*(one64:ℤ)) 100 = 4683743612465316*((2^1019:ℕ):ℤ) ∧
    round64 (35*(one64:ℤ)) 100 = 6305039478318694*((2^1020:ℕ):ℤ) := by decide +kernel

end Wits.Gaussian.V14.Saving
