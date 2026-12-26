/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainBuckets_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Chain
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table Route Marked Location Cutoff
variable {p : Parameters} {u v : Vertex} {P : Program} {S : Finset ℝ} {V : ℝ → Vertex}

def facingState : State → State
  | .coarse i => .coarse i
  | .fine _ r => .fine 0 r

def grouped (u v : Vertex) := coord u=coord v ∧ facingState u.kind=facingState v.kind
def incomingGroup (u v : Vertex) := grouped (mirror u) (mirror v)

variable {u' v' : Vertex} {D : Vertex → ℤ}

theorem group_same (h : grouped u v) : sameBucket u v := by
  refine ⟨h.1,?_⟩
  have hh := h.2
  unfold green
  cases h1 : u.kind <;> cases h2 : v.kind <;> simp [h1,h2,facingState] at hh ⊢

theorem in_same (h : incomingGroup u v) : sameBucket u v := by
  have hh := group_same h
  have hc := hh.1
  rw [mirror_at,mirror_at] at hc
  refine ⟨by omega,?_⟩
  have he := hh.2
  unfold green at he ⊢
  rw [kind_mirror,kind_mirror] at he
  cases h1 : u.kind <;> cases h2 : v.kind <;> simp [h1,h2,reverseState] at he ⊢

theorem group_hi (h : grouped u v) : hi u=hi v := by
  rw [hi,hi,h.1]
  have he := h.2
  cases h1 : u.kind <;> cases h2 : v.kind <;> simp [h1,h2,facingState,spaceR] at he ⊢
  exact congrArg Fin.val he

theorem group_lo (h : incomingGroup u v) : lo u=lo v := by
  have he := group_hi h
  rw [high_mirror,high_mirror] at he
  omega

theorem grouped_fee (hu : grouped u u') (hv : incomingGroup v v') (x y : ℕ) :
    virtualFee u v x y=virtualFee u' v' x y := by
  have hh : betweenSet u v = betweenSet u' v' := by
    rw [betweenSet,betweenSet,group_hi hu,group_lo hv]
  have h1 := hu.2
  have h2 := hv.2
  rw [kind_mirror,kind_mirror] at h2
  simp only [virtualFee,twoD,hh,hu.1,(in_same hv).1]
  generalize u.kind = s at *
  generalize u'.kind = s' at *
  generalize v.kind = t at *
  generalize v'.kind = t' at *
  cases s <;> cases s' <;> cases t <;> cases t' <;>
    simp [facingState,reverseState] at h1 h2 ⊢ <;> simp_all

theorem grouped_target (hu : grouped u u') (hv : incomingGroup v v') :
    edgeTarget u v=edgeTarget u' v' := target_invariant (group_same hu) (in_same hv)

end Wits.Gaussian.Local.Chain
