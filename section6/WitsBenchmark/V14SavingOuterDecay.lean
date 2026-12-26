/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoExpTail_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

def tailCost (l s : ℝ) := (120+2*s)^2*exp (-(l*s))

theorem exp_tail (hl : 0 < l) :
    IntegrableOn (tailCost l) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), tailCost l s) = 14400/l+480/l^2+8/l^3 := by
  let F := fun (k : ℕ) (s : ℝ) => s^k*exp (-(l*s))
  have h0 : IntegrableOn (F 0) (Ioi 0) := expMomentInt hl 0
  have h1 : IntegrableOn (F 1) (Ioi 0) := expMomentInt hl 1
  have h2 : IntegrableOn (F 2) (Ioi 0) := expMomentInt hl 2
  have ht : IntegrableOn (fun s => 14400*F 0 s+480*F 1 s) (Ioi 0) :=
    (h0.const_mul _).add (h1.const_mul _)
  have he : tailCost l = fun s => (14400*F 0 s+480*F 1 s)+4*F 2 s := by
    funext s
    unfold tailCost F
    ring
  rw [he]
  refine ⟨ht.add (h2.const_mul _),?_⟩
  rw [integral_add ht (h2.const_mul _),integral_add (h0.const_mul _) (h1.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul]
  unfold F
  rw [expMoment hl,expMoment hl,expMoment hl]
  norm_num [Nat.factorial]
  ring

end Wits.Gaussian.V14.Geo.OuterTrial
