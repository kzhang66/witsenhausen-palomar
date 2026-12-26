/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracGGIntegerRisk_T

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

set_option maxRecDepth 5500

def flipLeg (F : Leg a b g n m (1-r) (1-l)) : Leg a b g m n l r where
  x := F.y
  y := F.x
  D := F.D
  posx := F.posy
  posy := F.posx
  left := by
    intro t ht
    have hh := F.right (1-t) ⟨sub_le_sub_left ht.2 _,sub_le_sub_left ht.1 _⟩
    rw [sub_sub_cancel] at hh
    exact hh
  right := by
    intro t ht
    exact F.left (1-t) ⟨sub_le_sub_left ht.2 _,sub_le_sub_left ht.1 _⟩
  bound := by
    intro t ht
    have hh := F.bound (1-t) ⟨sub_le_sub_left ht.2 _,sub_le_sub_left ht.1 _⟩
    rw [limit,sub_sub_cancel,max_comm (1-t)] at hh
    exact hh
  valid := F.valid

theorem flip_cost (F : Leg a b g n m (1-r) (1-l)) (k : ℝ) :
    (flipLeg F).exactBill k = F.exactBill k := by
  have hh : (flipLeg F).integrand k = fun t => F.integrand k (1-t) := by
    ext t
    rw [Leg.integrand,Leg.integrand,core_symm]
    rfl
  rw [Leg.exactBill,Leg.exactBill,hh,intervalIntegral.integral_comp_sub_left]

def reverseIndex (i : ℕ) := 4199-i
theorem reverse_4200 (A : ℕ → ℝ) :
    ∑ i ∈ Finset.range 4200, A (reverseIndex i) = ∑ i ∈ Finset.range 4200, A i := by
  refine Finset.sum_bij (fun i _ => reverseIndex i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i h;simp only [Finset.mem_range,reverseIndex];omega
  · intro i hi j hj h
    rw [Finset.mem_range] at hi hj
    simp only [reverseIndex] at h;omega
  intro j hj
  rw [Finset.mem_range] at hj
  exact ⟨4199-j,Finset.mem_range.mpr (by omega),by simp only [reverseIndex];omega⟩

variable {s i j : ℕ}

theorem reverse_cell (hi : i < 4200) :
    point 4200 (reverseIndex i) = 1-point 4200 (i+1) ∧
    point 4200 (reverseIndex i+1) = 1-point 4200 i := by
  rw [reverseIndex,show 4199-i+1=4200-i by omega]
  unfold point
  rw [Nat.cast_sub (by omega : i ≤ 4199),Nat.cast_sub (by omega : i ≤ 4200)]
  push_cast
  constructor <;> ring

theorem reverse_leg (hs : 88 ≤ s) (hS : s ≤ 200) (hi : i < 4200)
    (ha : gap (s-1) ≤ a) (hb : b ≤ gap (s+1)) (hg : g ∈ Icc a b)
    (hv : VertexMix n m j w k) :
    ∃ F : Leg a b g m n (point 4200 i) (point 4200 (i+1)),
      line s j w k (reverseIndex i) ≤ F.exactBill (gap s) := by
  have hh := certified_leg hs hS (show reverseIndex i < 4200 by unfold reverseIndex;omega) ha hb hg hv
  rw [(reverse_cell hi).1,(reverse_cell hi).2] at hh
  obtain ⟨F,hF⟩ := hh
  exact ⟨flipLeg F,hF.trans (flip_cost F _).ge⟩

end Wits.Gaussian.Local.Table
