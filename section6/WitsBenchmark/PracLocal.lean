/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracCurved

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

open Dual

def inverseBranch (f : ℝ → ℝ) (a : ℝ) :=
  Function.invFunOn (inverseState 0.04 f) (basin f a)

theorem analytic_on_image {F : ℝ → ℝ} {S : Set ℝ} (hs : IsOpen S) (hi : InjOn F S)
    (hu : u ∈ S) (ha : AnalyticAt ℝ F u) (hn : deriv F u ≠ 0) :
    AnalyticAt ℝ (Function.invFunOn F S) (F u) ∧
    HasDerivAt (Function.invFunOn F S) (deriv F u)⁻¹ (F u) := by
  have h := (ha.contDiffAt (n := 1)).hasStrictDerivAt_deriv one_ne_zero
  have hd := h.hasStrictFDerivAt_equiv hn
  let p := hd.toOpenPartialHomeomorph F
  have hx : u ∈ p.source := hd.mem_toOpenPartialHomeomorph_source
  have hy : F u ∈ p.target := p.map_source hx
  have hp : AnalyticAt ℝ p.symm (F u) :=
    p.analyticAt_symm' hx ha hd.hasFDerivAt.fderiv
  have he : p.symm (F u) = u := p.left_inv hx
  have hm : ∀ᶠ y in 𝓝 (F u), p.symm y ∈ S :=
    hp.continuousAt (hs.mem_nhds (he.symm ▸ hu))
  have hr : ∀ᶠ y in 𝓝 (F u), F (p.symm y) = y :=
    by filter_upwards [p.open_target.mem_nhds hy] with y hy' using p.right_inv hy'
  have hx' : (p.symm : ℝ → ℝ) =ᶠ[𝓝 (F u)] Function.invFunOn F S := by
    filter_upwards [hm,hr] with y hy' hf
    have hq := hi.leftInvOn_invFunOn hy'
    rw [hf] at hq
    exact hq.symm
  have hv : HasDerivAt F (deriv F u) (p.symm (F u)) := by rw [he];exact h.hasDerivAt
  exact ⟨hp.congr hx',(hv.of_local_left_inverse hp.continuousAt hn hr).congr_of_eventuallyEq hx'.symm⟩

theorem inverse_on_basin (hf : Forced f) (a : ℝ) :
    StrictMonoOn (inverseState 0.04 f) (basin f a) := by
  intro u hu v hv huv
  unfold inverseState
  exact add_lt_add huv (mul_lt_mul_of_pos_left (hf.grad a hu hv huv) (by norm_num))

theorem analytic_branch (hf : Forced f) (hA : ∀ z, AnalyticAt ℝ f z) (hu : u ∈ basin f a)
    (ho : Opt 0.04 f x u) :
    inverseBranch f a x = u ∧ AnalyticAt ℝ (inverseBranch f a) x ∧
    HasDerivAt (inverseBranch f a) (1+(2*0.04)⁻¹*deriv (deriv f) u)⁻¹ x ∧
    0 < deriv (inverseBranch f a) x := by
  have ho' := inverse_state (by norm_num) hA ho
  have hx : IsOpen (basin f a) :=
    (isOpen_lt hf.diff.continuous continuous_const).connectedComponentIn
  have hv := (inverse_on_basin hf a).injOn
  have hh := hf.positive (connectedComponentIn_subset (low f) a hu)
  have hd : HasDerivAt (inverseState 0.04 f) (1+(2*0.04)⁻¹*deriv (deriv f) u) u :=
    (hasDerivAt_id' u).add (((hf.diff₂ u).hasDerivAt).const_mul _)
  have hp : 0 < deriv (inverseState 0.04 f) u := by rw [hd.deriv];positivity
  obtain ⟨han,hd'⟩ := analytic_on_image hx hv hu (analytic_state _ hA _) hp.ne'
  rw [← ho']
  refine ⟨hv.leftInvOn_invFunOn hu,han,by rwa [hd.deriv] at hd',?_⟩
  rw [inverseBranch,hd'.deriv]
  exact inv_pos.mpr hp

end Wits.Gaussian.Local.Low
