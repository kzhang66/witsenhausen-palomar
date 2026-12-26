/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseRays
public import WitsBenchmark.V14PhasePackSeries

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 3200
open Parameters

open V13.FixedPath

def A7 (u : ℤ) (r : Bool) (j : ℕ) := (walk7 u r j).1.toNat
def B7 (u : ℤ) (r : Bool) (j : ℕ) := (walk7 u r j).2.toNat

theorem e7_nonneg (a : ℤ) : 0 ≤ e7 a := by
  change 0 ≤ phaseSquare _ (9+1)
  rw [phaseSquare,prod430]
  exact Int.ediv_nonneg (mul_self_nonneg _) (Int.natCast_nonneg _)

theorem attenuation_nonneg : 0 ≤ attenuation := e7_nonneg _

theorem step_nonneg (u : ℤ) (r : Bool) (j : ℕ) :
    0 ≤ (walk7 u r j).1 ∧ 0 ≤ (walk7 u r j).2 := by
  induction j with
  | zero =>
    rw [walk7]
    exact ⟨Int.ediv_nonneg (mul_nonneg (Int.natCast_nonneg _) (e7_nonneg _))
      (Int.natCast_nonneg _),e7_nonneg _⟩
  | succ j ih =>
    rw [walk7,step7]
    exact ⟨Int.ediv_nonneg (mul_nonneg ih.1 ih.2) (Int.natCast_nonneg _),
      Int.ediv_nonneg (mul_nonneg ih.2 attenuation_nonneg) (Int.natCast_nonneg _)⟩

set_option exponentiation.threshold 1024 in
theorem nextNat_eq (a b : ℕ) :
    (nextNat a b:ℤ) = prod430 a b := by
  change (((a*b) >>> 430:ℕ):ℤ) = _
  rw [Nat.shiftRight_eq_div_pow,Int.natCast_ediv,Int.natCast_mul,prod430,d430]

theorem A7_eq (u : ℤ) (r : Bool) (j : ℕ) : (A7 u r j:ℤ) = (walk7 u r j).1 :=
  Int.toNat_of_nonneg (step_nonneg u r j).1
theorem B7_eq (u : ℤ) (r : Bool) (j : ℕ) : (B7 u r j:ℤ) = (walk7 u r j).2 :=
  Int.toNat_of_nonneg (step_nonneg u r j).2

theorem AB_steps (u : ℤ) (r : Bool) :
    Steps attenuation.toNat (A7 u r) (B7 u r) := by
  intro j
  constructor
  · apply Int.ofNat_inj.mp
    rw [nextNat_eq,A7_eq,B7_eq,A7_eq]
    rfl
  · apply Int.ofNat_inj.mp
    rw [nextNat_eq,B7_eq,Int.toNat_of_nonneg attenuation_nonneg,B7_eq]
    rfl

def ribbon7 (u : ℤ) :=
  ribbon attenuation.toNat (A7 u false 0) (B7 u false 0) (A7 u true 0) (B7 u true 0)

theorem ribbon7_eq (u : ℤ) :
    ribbon7 u = word7 false 3105 (A7 u false) 0 +
      word7 true 3105 (A7 u true) 0 * R7^3105 := by
  rw [ribbon7,ribbon,run3105_spec (AB_steps u false) false 0,
    run3105_spec (AB_steps u true) true 0,append_formula,if_pos rfl]

end Wits.Gaussian.V14.Phase
