/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeBranchLift

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open ClassicalBounds ClassicalBounds.Strips Central Reference
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
variable {θ : ℝ} {v : Fin 14 → ℝ} {T : ℝ → ℝ} {l : ℝ → Fin 13} {x W : ℝ}

/- Exact integer sums on all 143 lift entries. Both tables are in units 10^(-14).
   The central pin has no lift column. -/
def inputCap : Fin 6 → ℕ := ![2000,3500,17600,340000,27200000,11900000000]
def edge : Fin 11 → Fin 12 := ![11,10,9,8,7,6,1,2,3,4,5]
def liftCap : Fin 13 → ℕ :=
  ![5000000000,11000000,150000,10000,3000,2000,1300,
    2000,3000,10000,150000,11000000,5000000000]

theorem edge_eq : ∀ j, rank (edge j) = freeIndex j := by decide +kernel

theorem caps (i : Fin 6) : width i-driftCap i ≤ (inputCap i:ℝ)/10^14 := by
  fin_cases i <;> norm_num [width,driftCap,inputCap,Matrix.cons_val]

theorem velocity (ht : |θ-pinned| ≤ 1.02e-9)
    (hs : Fine.size (Vcost θ v) W ≤ 2.344e-12) (k : Fin 12) :
    |v (rank k)| ≤ (inputCap (level k):ℝ)/10^14 := by
  obtain ⟨hl,_,hn,hw⟩ := budget (level k)
  have h₁ := mul_le_mul_of_nonneg_right (lower_at_cut ht k) (sq_nonneg (v (rank k)))
  have h₂ : Vcost θ v ^ 2 ≤ (2.344e-12:ℝ)^2 :=
    (le_add_of_nonneg_right (sq_nonneg W)).trans (Real.sqrt_le_iff.mp hs).2
  have h₃ := le_of_mul_le_mul_left (h₁.trans ((one_cut θ v k).trans (h₂.trans hw))) hl
  have h₄ := le_of_sq_le_sq (by rwa [sq_abs] : |v (rank k)|^2 ≤
    (width (level k)-driftCap (level k))^2) (sub_nonneg.mpr hn)
  exact h₄.trans (caps _)

set_option maxHeartbeats 50000000 in
theorem row_sums : ∀ i : Fin 13,
    (∑ j : Fin 11, (atIndex (liftRows i) j.val).natAbs * inputCap (level (edge j))) ≤
      liftScale * liftCap i := by decide +kernel

theorem lift_bound (ht : |θ-pinned| ≤ 1.02e-9)
    (hs : Fine.size (Vcost θ v) W ≤ 2.344e-12) (i : Fin 13) :
    |lifted v i| ≤ (liftCap i:ℝ)/10^14 := by
  have hL : 0 < (liftScale:ℝ) := by norm_num [liftScale]
  have h : (∑ j : Fin 11, ((atIndex (liftRows i) j.val).natAbs:ℝ) *
      (inputCap (level (edge j)):ℝ)) ≤ (liftScale:ℝ) * liftCap i := by exact_mod_cast row_sums i
  unfold lifted
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := (∑ j : Fin 11, ((atIndex (liftRows i) j.val).natAbs:ℝ) *
      (inputCap (level (edge j)):ℝ))/((liftScale:ℝ)*10^14))
  · rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul,abs_div,abs_of_pos hL,← edge_eq j,Nat.cast_natAbs,Int.cast_abs]
    apply (mul_le_mul_of_nonneg_left (velocity ht hs (edge j))
      (div_nonneg (abs_nonneg _) hL.le)).trans
    rw [div_mul_div_comm]
  apply (div_le_div_of_nonneg_right h (by positivity)).trans
  rw [mul_div_mul_left _ _ (ne_of_gt hL)]

end Wits.Gaussian.V14.Inward.Arc
