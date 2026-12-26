/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoTrigSeries

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}

theorem trig_box (hj : j ≤ 194) :
    (ctg j:ℝ) ≤ (1+cos (freq*(j/100)))*100000000 ∧
    (1+cos (freq*(j/100)))*100000000 ≤ (ctg j:ℝ)+5 ∧
    (sin (freq*(j/100))/freq)*100000000 ≤ (stg j:ℝ) := by
  have h := inspect_spec angleOK angle_all (by omega : j < 195)
  rw [angleOK,decide_eq_true_eq] at h
  have hx : 0 ≤ freq*((j:ℝ)/100) := mul_nonneg freq_pos.le (by positivity)
  refine ⟨?_,?_,?_⟩
  · have ht := deg18 _ hx
    rw [series18] at ht
    have hu : (ctg j:ℝ)*den18 + sub18 j*100000000 ≤ (den18+(num18 j:ℝ))*100000000 := by
      exact_mod_cast h.1
    have hp : 0 < (den18:ℝ) := by exact_mod_cast (by decide : 0 < den18)
    have hv := (div_le_iff₀ hp).mp (sub_nonneg.mp ht)
    apply le_of_mul_le_mul_right _ hp
    linarith only [hu,hv]
  · have ht := deg20 _ hx
    rw [series20] at ht
    have hu : ((num20 j:ℝ)+den20)*100000000 ≤ ((ctg j:ℝ)+5)*den20+sub20 j*100000000 := by
      exact_mod_cast h.2.1
    have hp : 0 < (den20:ℝ) := by exact_mod_cast (by decide : 0 < den20)
    have hv := (le_div_iff₀ hp).mp (sub_nonneg.mp ht)
    apply le_of_mul_le_mul_right _ hp
    linarith only [hu,hv]
  have ht := deg21 _ hx
  rw [series21] at ht
  have hu : (num21 j:ℝ)*100000000 ≤ (stg j:ℝ)*den21+sub21 j*100000000 := by
    exact_mod_cast h.2.2
  have hp : 0 < (den21:ℝ) := by exact_mod_cast (by decide : 0 < den21)
  have hv := (le_div_iff₀ hp).mp ((div_le_iff₀ freq_pos).mpr (sub_nonneg.mp ht))
  apply le_of_mul_le_mul_right _ hp
  linarith only [hu,hv]

end Wits.Gaussian.V14.Geo
