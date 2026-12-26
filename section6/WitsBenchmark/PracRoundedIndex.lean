/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracStreet

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

def index (a t : ℝ) := ⌊a/0.04+t⌋
theorem index_move (a t : ℝ) : site (index a t) = move a t := rfl

theorem index_dist (a : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : |site (index a t)-a| < 0.04 := by
  change |increment a t| < _
  rw [increment_eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.04)]
  linarith only [knot_error (a/0.04) ht]

theorem grid_order {i j : ℤ} : site i ≤ site j ↔ i ≤ j := by
  rw [site,site,← Int.cast_le (R:=ℝ)]
  constructor <;> intro h <;> linarith

theorem no_cross (a : ℝ) (ht : t ∈ Ico (0:ℝ) 1) {j : ℤ} :
    (j < index a t → site j < a) ∧ (index a t < j → a < site j) := by
  have hd := abs_lt.mp (index_dist a ht)
  unfold site at *
  constructor
  · intro hj
    have hj' : (j:ℝ)+1 ≤ index a t := by exact_mod_cast (show j+1 ≤ index a t by omega)
    linarith only [hd.2,hj']
  intro hj
  have hj' : (index a t:ℝ)+1 ≤ j := by exact_mod_cast (show index a t+1 ≤ j by omega)
  linarith only [hd.1,hj']

theorem index_owned (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ 2*|y|+b) (ha : Center (R h) a) {L U : Option ℝ}
    (st : Street h a L U) (ht : t ∈ Ico (0:ℝ) 1) :
    territory h a L U (site (index a t)) := by
  refine near_owns hc hm hb hg ha (st.neighbor _) ((index_dist a ht).le.trans ?_)
  split <;> norm_num

variable {P : ℝ → Prop} {i j k' : ℤ}
theorem Block.inside (hp : Block a P) (hi : |site i-a| < 0.04)
    (hj : i-39 ≤ j) (hj' : j ≤ i+39) : P (site j) := by
  apply hp.contains
  have hl : (i:ℝ)-39 ≤ j := by exact_mod_cast hj
  have hr : (j:ℝ) ≤ i+39 := by exact_mod_cast hj'
  unfold site at *
  rw [abs_le]
  constructor <;> linarith only [(abs_lt.mp hi).1,(abs_lt.mp hi).2,hl,hr]

theorem Block.outside (hp : Block a P) (hi : |site i-a| < 0.04)
    (hj : P (site j)) : i-87 ≤ j ∧ j ≤ i+87 := by
  have hd := abs_lt.mp (hp.radius hj)
  have he := abs_lt.mp hi
  unfold site at *
  have hl : (i:ℝ)-88 < j := by linarith only [hd.1,he.2]
  have hr : (j:ℝ) < i+88 := by linarith only [hd.2,he.1]
  have hu : i-88 < j := by exact_mod_cast hl
  have hv : j < i+88 := by exact_mod_cast hr
  omega

theorem Block.middle (hp : Block a P) (hi : P (site i)) (hk : P (site k'))
    (hij : i ≤ j) (hjk : j ≤ k') : P (site j) := by
  rcases le_total (site j) a with h|h
  · exact hp.interval hi (mem_uIcc.mpr (.inr ⟨grid_order.mpr hij,h⟩))
  exact hp.interval hk (mem_uIcc.mpr (.inl ⟨h,grid_order.mpr hjk⟩))

end Wits.Gaussian.Local.Sites
