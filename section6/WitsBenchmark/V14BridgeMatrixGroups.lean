/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeMatrixCharge

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
/-- Both intervals exclude the endpoint of D. At exactly 49.5 the state
    belongs to the high group on its respective side. -/
def states (s : Bool) : Set ℝ :=
  if s then Ioc 49.4 55.4 else Ico (-55.4) (-49.4)
def obs (s : Bool) : Set ℝ := if s then Ioi 0 else (Ioi 0)ᶜ
def signed (s : Bool) (T : ℝ → ℝ) (x : ℝ) := if s then T x else -T x
def low (s : Bool) (T : ℝ → ℝ) := states s ∩ {x | signed s T x < 49.5}
def high (s : Bool) (T : ℝ → ℝ) := states s ∩ {x | 49.5 ≤ signed s T x}

theorem states_meas (s : Bool) : MeasurableSet (states s) := by
  cases s
  · exact measurableSet_Ico
  exact measurableSet_Ioc

theorem low_meas (ht : T ∈ classical.canonical) (s : Bool) : MeasurableSet (low s T) := by
  have hh : Measurable (signed s T) := by cases s;exact ht.1.sig.neg;exact ht.1.sig
  exact (states_meas s).inter (measurableSet_lt hh measurable_const)

theorem high_meas (ht : T ∈ classical.canonical) (s : Bool) : MeasurableSet (high s T) := by
  have hh : Measurable (signed s T) := by cases s;exact ht.1.sig.neg;exact ht.1.sig
  exact (states_meas s).inter (measurableSet_le measurable_const hh)

def actualRay (ht : T ∈ classical.canonical) (s : Bool) :
    Ray classical.source (classical.k^2) T (innerObs classical TwoPass.D T)
      (innerFit classical TwoPass.D T) (obs s) where
  low := exactGroup ht (obs s) (low_meas ht s) (by norm_num)
  high := exactGroup ht (obs s) (high_meas ht s) (by norm_num)
  split := Set.disjoint_left.mpr fun x hl hh =>
    not_le_of_gt (show signed s T x < 49.5 from hl.2) (show 49.5 ≤ signed s T x from hh.2)

theorem ray_states (ht : T ∈ classical.canonical) (s : Bool) :
    (actualRay ht s).states = states s := by
  change low s T ∪ high s T = states s
  ext x
  exact ⟨fun h => h.elim (fun h => h.1) (fun h => h.1),fun h =>
    (lt_or_ge (signed s T x) 49.5).imp (fun hp => ⟨h,hp⟩) (fun hp => ⟨h,hp⟩)⟩

def exactTail (T : ℝ → ℝ) (s : Bool) :=
  (∫ x in low s T, tailRate T (obs s) (budget (low s T) 0.0004) x ∂classical.source) +
  (∫ x in high s T, tailRate T (obs s) (budget (high s T) 0.9996) x ∂classical.source)

theorem sum_eq (ht : T ∈ classical.canonical) (s : Bool) :
    (actualRay ht s).sum = exactTail T s := rfl

theorem separated (ht : T ∈ classical.canonical) :
    Disjoint (actualRay ht true).states (actualRay ht false).states ∧
      (actualRay ht true).states ∪ (actualRay ht false).states ⊆ TwoPass.Dᶜ := by
  rw [ray_states,ray_states]
  change Disjoint (Ioc (49.4:ℝ) 55.4) (Ico (-55.4) (-49.4)) ∧
    Ioc (49.4:ℝ) 55.4 ∪ Ico (-55.4) (-49.4) ⊆ (Icc (-49.4) 49.4)ᶜ
  constructor
  · exact Set.disjoint_left.mpr fun _ h k => by linarith only [h.1,k.2]
  intro x hx hh
  exact hx.elim (fun h => not_le.mpr h.1 hh.2) (fun h => not_le.mpr h.2 hh.1)

theorem minimal_iff {a : List ℕ} {r j b : ℕ} (h : FloorAt a r j b) (z : ℝ) :
    TwoPass.represented a z ↔ (r:ℝ)/10^43 ≤ z := by
  constructor
  · rintro ⟨n,hn,hz⟩
    have hr : r ≤ n := of_decide_eq_true ((List.all_eq_true.mp h.2.2.1) _ hn)
    exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hr) (by positivity)) hz
  intro hz
  exact ⟨r,List.mem_of_getElem? h.2.1,hz⟩

theorem by_integrals (ht : T ∈ classical.canonical) {a : List ℕ} {r j b : ℕ}
    (hh : FloorAt a r j b)
    (he : ∀ s, (r:ℝ)/10^43 ≤ exactTail T s) : TwoPass.comparisons T a := by
  obtain ⟨hd,hs⟩ := separated ht
  exact ⟨actualRay ht true,actualRay ht false,hd,hs,
    (minimal_iff hh _).2 (he true),(minimal_iff hh _).2 (he false)⟩
end Wits.Gaussian.V14.RayProof
