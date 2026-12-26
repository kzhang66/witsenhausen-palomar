/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracMarkedExclude

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Marked
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

variable {i j : ℤ} {C : ℝ → ℝ}

theorem budget_of_upper (hi : Integrable C uniform)
    (hu : (∫ t, C t ∂uniform) ≤ 10^11*(v+1/37500)) (hv : v ≤ 0.166922311) : Budget C :=
  ⟨hi,by linarith only [hu,hv,ceiling_value.2]⟩

theorem zero_index (ht : t ∈ Ico (0:ℝ) 1) : index 0 t = 0 := by
  rw [index,zero_div,zero_add,Int.floor_eq_iff]
  simpa using ht

theorem index_high (ha : a ≤ site i) (ht : t ∈ Ico (0:ℝ) 1) : index a t ≤ i := by
  have hx := rounded_high (a:=0) (z:=a) (i:=i) (by simpa using ha) t
  rwa [steps,zero_index ht,sub_zero] at hx

theorem index_low (ha : site i ≤ a) (ht : t ∈ Ico (0:ℝ) 1) : i ≤ index a t := by
  have hx := rounded_low (a:=0) (z:=a) (i:=i) (by simpa using ha) t
  rwa [steps,zero_index ht,sub_zero] at hx

theorem mark_node (ha : |a| ≤ site i) (ht : t ∈ Ico (0:ℝ) 1) : |index a t| ≤ i := by
  have hh : site (-i) ≤ a := by
    rw [site,Int.cast_neg,mul_neg];exact (abs_le.mp ha).1
  exact abs_le.mpr ⟨index_low hh ht,index_high (abs_le.mp ha).2 ht⟩

theorem mark_meets (ha : a ≤ site i) (hz : -(site i) ≤ z) (ht : t ∈ Ico (0:ℝ) 1) :
    index a t ≤ i ∧ -i ≤ index z t := by
  refine ⟨index_high ha ht,index_low ?_ ht⟩
  rw [site,Int.cast_neg,mul_neg];exact hz

theorem no_marked_node (h : Budget C) (ha : |a| ≤ site i)
    (hr : ∀ t ∈ Ico (0:ℝ) 1, |index a t| ≤ i → r ≤ f a → goal ≤ C t) : f a < r := by
  by_contra! h1
  exact h.no_flat (fun _ ht => hr _ ht (mark_node ha ht) h1)

theorem no_marked_pair (h : Budget C) (ha : site i ≤ a) (hb : a ≤ site j) {q : ℤ}
    (hr : ∀ t ∈ Ico (0:ℝ) 1, i ≤ index a t → index a t ≤ j →
      steps a z t ≤ q → goal ≤ C t) : site q < z-a := by
  by_contra! hx
  exact h.no_flat fun t ht => hr t ht (index_low ha ht) (index_high hb ht) (rounded_high hx t)

end Wits.Gaussian.Local.Marked
