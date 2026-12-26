/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhasePackRays
public import WitsBenchmark.V14PhasePackValue
public import WitsBenchmark.V14PhaseRows

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 3200
open Parameters

open V13.FixedPath

def coeffs7 (u : ℤ) (p : Directions) := A7 u p.1 p.2.val

theorem locate7_eq (u : ℤ) (p : Directions) :
    label7 (left135 u) p = locate u p := by
  rcases p with ⟨_|_,i⟩ <;>
    simp only [label7,place,locate,index7At,Bool.false_eq_true,if_true,if_false] <;> omega

theorem double_formula (q : Bool) (h : ℤ → ℕ) (u : ℤ) :
    rowSum7 q h u (left135 u) (coeffs7 u) =
      double7 (rowCoeff7 q (restored7 h) u) retained135 u := by
  rw [rowSum7,Fintype.sum_prod_type,Fintype.sum_bool,double7,side7_eq,side7_eq]
  simp only [locate7_eq,coeffs7,A7_eq]
  rfl

def seeds7 (u : ℤ) := (A7 u false 0,B7 u false 0,A7 u true 0,B7 u true 0)
def isSeed7 (p : RayRow) := seeds7 p.u = (p.a,p.b,p.d,p.e)

theorem pulse_formula (p : RayRow) (hp : isSeed7 p) :
    rawPulse attenuation.toNat p = packet7 (coeffs7 p.u) := by
  have hf : rawPulse attenuation.toNat p = ribbon7 p.u := by
    simp only [isSeed7,seeds7,Prod.mk.injEq] at hp
    rw [rawPulse,ribbon7,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2]
  rw [hf,ribbon7_eq]
  exact (packet_sum (A7 p.u)).symm

theorem charge_row (p : RayRow) (hp : isSeed7 p)
    (ha : ∀ d, coeffs7 p.u d ≤ full7)
    {h : ℤ → ℕ} (hh : ∀ k, h k ≤ hlimit)
    (h₀ : -7000 ≤ leftIndex p) (h₁ : leftIndex p ≤ 7000) :
    charge7 p (rawPulse attenuation.toNat p) (wordH7 false h) (wordH7 true h) =
      row7 p.q (restored7 h) p.x p.u := by
  rw [pulse_formula p hp,charge_formula p ha hh h₀ h₁]
  exact congrArg (evalCharge7 p) (double_formula p.q h p.u)

end Wits.Gaussian.V14.Phase
