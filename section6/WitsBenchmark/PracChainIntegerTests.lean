/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainHundred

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

variable {D : Vertex → ℤ}

def redCost (D : Vertex → ℤ) (v : Vertex) := (vertexPay v:ℤ) - D v
def complement (D : Vertex → ℤ) (u v : Vertex) :=
  min (redCost D v) (D (mirror v) - edgeTarget u v)

def left100 (D : Vertex → ℤ) (u : Vertex) :=
  100*D u + closing u - 3499781991720
def right100 (D : Vertex → ℤ) (v : Vertex) :=
  opening v + 100*redCost D v
def reverse100 (D : Vertex → ℤ) (v : Vertex) :=
  opening v + 100*D (mirror v)

def singleTest (D : Vertex → ℤ) (v : Vertex) :=
  0 ≤ right100 D v ∧ 100*(finalTarget v - D v) ≤ closing v ∧
    vertexTarget v + redCost D v ≤ D (mirror v)
def bigTest (D : Vertex → ℤ) (u v : Vertex) :=
  0 ≤ left100 D u + min (right100 D v) (reverse100 D v - 100*edgeTarget u v)
def smallTest (D : Vertex → ℤ) (u v : Vertex) :=
  0 ≤ D u + (shortFee u v:ℤ) + complement D u v

theorem single_exact (v : Vertex) : singleTest D v ↔
    D v ≤ costs.program.start v + costs.program.price v ∧
    finalTarget v ≤ D v + costs.program.finish v ∧
    vertexTarget v ≤ D v + D (mirror v) - costs.program.price v := by
  rw [← sub_le_iff_le_add,← sub_le_iff_le_add' (a:=finalTarget v) (b:=D v),
    start_scaled,finish_scaled]
  rw [show costs.program.price v=(vertexPay v:ℤ) by rfl]
  unfold singleTest right100 redCost
  omega

theorem big_exact (hh : 200 ≤ coord v - coord u) :
    bigTest D u v ↔ need D u v ≤ D u + costs.program.between u v := by
  rw [← sub_le_iff_le_add',long_scaled hh]
  rw [need,show costs.program.price v=(vertexPay v:ℤ) by rfl]
  unfold bigTest left100 right100 reverse100 redCost
  omega

theorem small_exact (hh : coord v - coord u < 200) :
    smallTest D u v ↔ need D u v ≤ D u + costs.program.between u v := by
  have he : costs.program.between u v=(shortFee u v:ℤ) := if_pos hh
  rw [he,need,show costs.program.price v=(vertexPay v:ℤ) by rfl]
  unfold smallTest complement redCost
  omega

theorem integer_criterion : Labels D ↔ (∀ v, singleTest D v) ∧
    (∀ u v, 200 ≤ coord v-coord u → bigTest D u v) ∧
    (∀ u v, legal u v → coord v-coord u < 200 → smallTest D u v) := by
  constructor
  · intro hd
    refine ⟨fun v => (single_exact v).mpr (hd.single v),?_,
      fun u v he hh => (small_exact hh).mpr (hd.pair u v he)⟩
    intro u v hh
    exact (big_exact hh).mpr (hd.pair u v ⟨by omega,fun he => by omega⟩)
  rintro ⟨hs,hb,hk⟩
  refine ⟨fun v => (single_exact v).mp (hs v),?_⟩
  intro u v he
  rcases lt_or_ge (coord v-coord u) 200 with h|h
  · exact (small_exact h).mp (hk _ _ he h)
  exact (big_exact h).mp (hb _ _ h)

end Wits.Gaussian.Local.Chain
