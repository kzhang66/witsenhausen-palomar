/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracTailSum
public import WitsBenchmark.PracRejoin

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem whole (hd : 0 < d) (hb : d ≤ 1) (hq : q ≤ 3.2) (hc : Column d q 0 6 c) :
    (∀ z, 0 < penalty d q z) ∧ Integrable (quotient d q) noise ∧
    1-c-0.00014 ≤ cq d q := by
  have hp (z : ℝ) : 0 < penalty d q z := by
    rcases lt_or_ge |z| 6 with h|h
    · have he := hc.pos _ (show |z| ∈ Ico (0:ℝ) 6 from ⟨abs_nonneg _,h⟩)
      rcases le_total 0 z with hz|hz
      · rw [abs_of_nonneg hz] at he;exact he.1
      rw [abs_of_nonpos hz,neg_neg] at he;exact he.2
    exact (outer_den hd hb hq h).1
  obtain ⟨hi,he⟩ := tail_sum hd hb hq
  have hu := hc.int.union hi
  rw [Ico_union_Ici_eq_Ici (by norm_num : (0:ℝ)≤6)] at hu
  obtain ⟨hi',he'⟩ := join_line hp hu
  refine ⟨hp,hi',?_⟩
  have hd' : Disjoint (Ico (0:ℝ) 6) (Ici 6) :=
    disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge (mem_Ici.mp h2) h1.2
  rw [cq,he',← Ico_union_Ici_eq_Ici (by norm_num : (0:ℝ)≤6),
    setIntegral_union hd' measurableSet_Ici hc.int hi]
  linarith only [he,hc.cap]

end Wits.Gaussian.Local.Low.GridBound
