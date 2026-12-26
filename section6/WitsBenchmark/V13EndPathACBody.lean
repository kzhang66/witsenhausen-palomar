/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathACRegular
public import WitsBenchmark.V13EndPathACJointJet_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

open Metric
variable {f : ℂ → ℝ → ℂ} {R M : ℝ}

def cBodyRow (i : Fin 13) (τ : ℂ) (x : ℝ) :=
  phaseSource i τ x*(2*cRow false true i τ x * ell i τ x)
def cBody (i : Fin 13) (τ : ℂ) := ∫ x in (-1:ℝ)..1, cBodyRow i τ x

theorem cBodyRow_cont {S : Set (ℂ × ℝ)} (hr : ∀ p ∈ S, regularPhase false p.1)
    (hl : ∀ p ∈ S, diskLength i p.1 ≠ 0) :
    ContinuousOn (Function.uncurry (cBodyRow i)) S := by
  let T : S → ℂ := fun p => p.val.1
  let X₀ : S → ℝ := fun p => p.val.2
  have ht : Continuous T := continuous_subtype_val.fst
  have hx : Continuous X₀ := continuous_subtype_val.snd
  have hs := joint_source ht hx i
  have hu := cRow_cont_param ht hx (fun p => hr p.val p.property) true i
  have he := joint_ell ht (Complex.continuous_ofReal.comp hx) (fun p => hl p.val p.property)
  apply continuousOn_iff_continuous_restrict.mpr
  exact hs.mul ((continuous_const.mul hu).mul he)

theorem cBodyRow_diff (hr : regularPhase false τ) (hl : diskLength i τ ≠ 0) (x : ℝ) :
    DifferentiableAt ℂ (fun z => cBodyRow i z x) τ :=
  (phase_source_diff i τ x).mul
    (((cRow_diff hr true i x).const_mul _).mul (phase_ell_diff hl x))

theorem cBody_diff (ht : phaseOk τ) (i : Fin 13) : DifferentiableAt ℂ (cBody i) τ := by
  obtain ⟨r,hr,hb⟩ := phase_tube (phase_regular ht false)
  have he := (disk_derivatives i τ 0).1.continuousAt.eventually_ne (length_nonzero ht i)
  obtain ⟨R,hR,ha⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (closedBall_mem_nhds τ hr) he)
  exact phase_diff_integral (f:=cBodyRow i) (by norm_num) hR
    (cBodyRow_cont (fun _ hp => hb _ (ha hp.1).1) (fun _ hp => (ha hp.1).2))
    fun z hz x _ => cBodyRow_diff (hb _ (ha hz).1) (ha hz).2 x

end Wits.Gaussian.V13.FixedPath
