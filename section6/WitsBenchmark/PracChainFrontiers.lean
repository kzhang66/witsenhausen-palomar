/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainFaces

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

variable {u' v' : Vertex} {D : Vertex → ℤ}

def trial (D : Vertex → ℤ) (marked : Bool) (v : Vertex) :=
  if marked then D (mirror v) else redCost D v

def joint (D : Vertex → ℤ) (marked : Bool) (u v : Vertex) :=
  D u + (shortFee u v:ℤ) + trial D marked v -
    (if marked then edgeTarget u v else 0)

theorem trial_exact (u v : Vertex) :
    smallTest D u v ↔ ∀ j, 0 ≤ joint D j u v := by
  simp only [smallTest,complement,Bool.forall_bool,joint,trial,Bool.false_eq_true,if_false,
    if_true]
  omega

theorem cheap_rectangle {j : Bool} {a b x y : ℤ} {m n : ℕ} (hu : a ≤ D u)
    (hv : b ≤ trial D j v) (hm : m ≤ massKey u) (hn : n ≤ massKey v)
    (ht : (if j then edgeTarget u v else (0:ℤ)) ≤ x)
    (hy : y ≤ virtualFee u v m n)
    (h : x ≤ a+y+b) : 0 ≤ joint D j u v := by
  have hh : (virtualFee u v m n:ℤ) ≤ shortFee u v := by
    rw [← fee_at_key]
    exact Int.ofNat_le.mpr (rising_fee _ _ hm hn)
  unfold joint
  omega

theorem covered_point {j : Bool} (hu : grouped u u') (hv : incomingGroup v v')
    (ha : D u' ≤ D u) (hb : trial D j v' ≤ trial D j v)
    (hm : massKey u' ≤ massKey u) (hn : massKey v' ≤ massKey v)
    (h : 0 ≤ joint D j u' v') : 0 ≤ joint D j u v := by
  have hf : (shortFee u' v':ℤ) ≤ virtualFee u v (massKey u') (massKey v') := by
    rw [grouped_fee hu hv,fee_at_key]
  unfold joint at h
  rw [← grouped_target hu hv] at h
  exact cheap_rectangle ha hb hm hn le_rfl hf (sub_nonneg.mp h)

theorem first_bound {j : Bool} {x y : ℤ} (ha : x ≤ D u) (hb : y ≤ trial D j v)
    (hc : (if j then edgeTarget u v else (0:ℤ)) ≤ x+y) : 0 ≤ joint D j u v := by
  have hh : 0 ≤ (shortFee u v:ℤ) := by omega
  unfold joint
  omega

def CheckFrontiers (D : Vertex → ℤ) :=
  ∀ u v, legal u v → coord v-coord u < 200 → ∀ j,
    ∃ u' v', grouped u u' ∧ incomingGroup v v' ∧
      D u' ≤ D u ∧ trial D j v' ≤ trial D j v ∧ massKey u' ≤ massKey u ∧
      massKey v' ≤ massKey v ∧ 0 ≤ joint D j u' v'

theorem frontiers_ok (h : CheckFrontiers D) (he : legal u v) (hs : coord v-coord u < 200) :
    smallTest D u v := by
  apply (trial_exact _ _).mpr
  intro j
  obtain ⟨_,_,h1,h2,h3,h4,h5,h6,h7⟩ := h _ _ he hs j
  exact covered_point h1 h2 h3 h4 h5 h6 h7

end Wits.Gaussian.Local.Chain
