/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRiseTail

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Rise
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters Trace
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {U : Band} {A : List Attempt}

def entry (A : List Attempt) (i : ℕ) := A[i]?.getD ⟨0,0,0,0⟩
def located (A : List Attempt) :=
  decide (A.length = 129) && (List.range 129).all
    (fun i => decide ((entry A i).z = 250*Int.ofNat i))
def field (A : List Attempt) (i : ℕ) := read (entry A i).c
def heights (h : ℝ → ℝ) (u : ℝ) (A : List Attempt) :=
  ∀ i : ℕ, i < 129 → ∀ z : ℝ, z ≤ (i:ℝ)/40 → h (u+z)-u ≤ field A i

structure Ready (U : Band) (A : List Attempt) : Prop where
  base : 64000 ≤ U.base
  rate : 0 < U.k
  shape : located A = true
  costs : A.all (accept U) = true

theorem heights_of_ready (ht : T ∈ p.canonical) (hp : p.σ=5) (hr : read U.base ≤ r)
    (h : Ready U A) (ha : span U T r) :
    heights (p.fit T) (T r) A := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hh := h.shape
  rw [located,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hh
  intro i hi z hz
  have he := of_decide_eq_true (hh.2 i (List.mem_range.mpr hi))
  have hx : read (entry A i).z = (i:ℝ)/40 := by
    rw [read,he,Int.ofNat_eq_natCast]
    push_cast;ring
  have hm : entry A i ∈ A := by
    have hl : i < A.length := by rw [hh.1];exact hi
    rw [entry,List.getElem?_eq_getElem hl,Option.getD_some]
    exact List.getElem_mem hl
  have hd := can_use h.base h.rate (List.all_eq_true.mp h.costs _ hm)
  rw [← hx] at hz
  exact (sub_le_sub (post_mono _ (add_le_add le_rfl hz)) le_rfl).trans (global_height ht hp hr hd ha)

theorem heights_of_row (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hrow : TravelSpec V a b j) (hv : R (p.fit T) (T r) ≤ V)
    (hd : 1.5 ≤ T r-r) (he : e ≤ min (T r-r) 4.6-1.5)
    (hr : read U.base ≤ r) (h : Ready U A)
    (ha : read U.k ≤ a+0.28*e) (hb : read U.l ≤ b+0.65*e) (hj : read U.j ≤ j+0.8*e) :
    heights (p.fit T) (T r) A :=
  heights_of_ready ht hp hr h (fun _ hs => physical ht hk hrow hv hd he (read_pos.mpr h.rate)
    ha hb hj hs)

end Wits.Gaussian.Local.Low.Rise
