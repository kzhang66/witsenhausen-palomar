/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRationalFactor_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 5000
variable {s N i j : ℕ}

def VertexMix (m n : ℝ) (j : ℕ) (w k : ℝ) :=
  w ∈ Icc (0:ℝ) 1 ∧ 0 < k ∧ k ≤ m ∧ 0 < k*((1-w)*ratio j+w*ratio (j+1)) ∧
  k*((1-w)*ratio j+w*ratio (j+1)) ≤ n

theorem certified_leg (hs : 88 ≤ s) (hS : s ≤ 200) (hi : i < 4200)
    (ha : gap (s-1) ≤ a) (hb : b ≤ gap (s+1)) (hg : g ∈ Icc a b)
    (hv : VertexMix m n j w k) :
    ∃ F : Leg a b g m n (point 4200 i) (point 4200 (i+1)),
      line s j w k i ≤ F.exactBill (gap s) := by
  obtain ⟨hw,hk,hk',hn,hn'⟩ := hv
  have hq := ha.trans hg.1
  have hl := massW_pos s 4200 i
  have hr := massW_pos s 4200 (4200-1-i)
  have ht := cutoff_cap hs hS hi
  let v := k*((1-w)*ratio j+w*ratio (j+1))
  let F : Leg a b g m n (point 4200 i) (point 4200 (i+1)) := {
    x := k*massW s 4200 i
    y := v*massW s 4200 (4200-1-i)
    D := cutoff s 4200 i
    posx := mul_pos hk hl
    posy := mul_pos hn hr
    left := fun t h => mul_le_mul hk' (left_weight hs hq hi h) hl.le (hk.le.trans hk')
    right := fun t h => mul_le_mul hn' (right_weight hs hq hi h) hr.le (hn.le.trans hn')
    bound := fun t h => limit_dominates hs ha hb (hg.1.trans hg.2) h
    valid := rebate_pos ht.1 ht.2 }
  refine ⟨F,?_⟩
  have hh := F.interpolate (gap_pos (show 0 < s by omega)).le
    (show 0 ≤ ratio j by unfold ratio;positivity)
    (show 0 ≤ ratio (j+1) by unfold ratio;positivity)
    hw (show F.x = k*massW s 4200 i by rfl)
    (show F.y = v*massW s 4200 (4200-1-i) by rfl)
    hk.le hl hr.le (cell_bounds hi).2.1
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (sample_lower hs hS hi j) (sub_nonneg.mpr hw.2))
    (mul_le_mul_of_nonneg_left (sample_lower hs hS hi (j+1)) hw.1)) hk.le).trans hh

theorem grid_supports (hs : 88 ≤ s) (hS : s+1 ≤ 200)
    (hg : g ∈ Icc (gap s) (gap (s+1)))
    (h1 : VertexMix m n i w x) (h2 : VertexMix m n j v y) :
    Supports 4200 (gap s) (gap (s+1)) g m n (line s i w x) (line (s+1) j v y) := by
  intro k hk
  have h3 : gap (s-1) ≤ gap s := by rw [step_down (by omega)];linarith
  have h4 : gap (s+1) ≤ gap (s+1+1) := by rw [step_up (s+1)];linarith
  obtain ⟨F,hF⟩ := certified_leg hs (by omega) hk h3 le_rfl hg h1
  obtain ⟨G,hG⟩ := certified_leg (by omega : 88 ≤ s+1) hS hk (by rw [Nat.add_sub_cancel]) h4 hg h2
  exact ⟨F,G,hF,hG⟩

end Wits.Gaussian.Local.Table
