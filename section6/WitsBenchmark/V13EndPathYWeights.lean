/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathYExp

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


set_option maxRecDepth 65000
set_option maxHeartbeats 75000000
set_option Elab.async false

def lambdaN : Fin 11 → ℕ := ![
  28505527094004484,
  12414991721874954240,
  992002551847235092480,
  19817163761745666244608,
  126540696249527896637440,
  306357816874457649643520,
  126540696249526168584192,
  19817163761744978378752,
  992002551847168507904,
  12414991721873547264,
  28505527093999288]
def lambdaUnit : ℕ := 2^80
def lam (k : Fin 11) := (lambdaN k:ℝ)/lambdaUnit
def normalN : ℕ := 9782036252449034628494333247067728762765872484915947270
def normalScale : ℕ := 2^184
def eTop (k : Fin 11) := (cutZ (freeIndex k)).natAbs^2
def eBot := 50*arcScale^2
def eRange (k : Fin 11) := twoSided (eTop k) eBot 80
def massBot := 5*normalScale*acc
def centralMin (k : Fin 11) := normalN*(eRange k).1
def centralMax (k : Fin 11) := (normalN+1)*(eRange k).2
def tightBase : ℕ := 10^14

theorem check_weights : ∀ k : Fin 11,
    3*lambdaUnit^2 < 10^16*lambdaN k^2 ∧ eTop k < denominator eBot ∧
    (tightBase-1)*massBot*lambdaN k^2 ≤ tightBase*centralMin k*lambdaUnit^2 ∧
    tightBase*centralMax k*lambdaUnit^2 ≤ (tightBase+1)*massBot*lambdaN k^2 := by
  decide +kernel

end Wits.Gaussian.V13.FixedPath
