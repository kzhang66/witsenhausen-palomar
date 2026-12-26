/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAALattice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Wits.Gaussian.V13.Discrete
variable {F : ℂ → ℂ} {A B D M W : ℝ}

theorem left135_tail (k : ℤ) :
    outside60 (grid135 k) ≤ geometric135 (-8100) k := by
  unfold outside60
  by_cases h : grid135 k-60 ∈ Ici (0:ℝ)
  · rw [indicator_of_mem h]
    have h' : 0 ≤ grid135 k-60 := h
    rw [grid135] at h'
    have hv : (0:ℝ) ≤ k+(-8100:ℤ) := by push_cast;linarith only [h']
    have he : -(12*(grid135 k-60)) = ((k+(-8100:ℤ)).natAbs:ℝ)*(-(12/135)) := by
      rw [grid135,Nat.cast_natAbs,Int.cast_abs,Int.cast_add,abs_of_nonneg hv]
      push_cast
      ring
    rw [he,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le base135 _
  rw [indicator_of_notMem h]
  exact geometric135_nonneg _ _

theorem both135_tail (k : ℤ) : twoSided60 (grid135 k) ≤ lattice135 k := by
  refine add_le_add (left135_tail k) ?_
  have hh := left135_tail (-k)
  rw [show grid135 (-k) = -grid135 k by simp [grid135,neg_div],geometric135,
    show -k+ -8100 = -(k+8100) by omega,Int.natAbs_neg] at hh
  exact hh

theorem outside135 {k : ℤ} (hk : k ∉ retained135) : 60 ≤ |grid135 k| := by
  by_contra! hh
  obtain ⟨hl,hu⟩ := abs_lt.mp hh
  unfold grid135 at hl hu
  exact hk (Finset.mem_Icc.mpr ⟨by exact_mod_cast (show (-8100:ℝ) ≤ k by linarith),
    by exact_mod_cast (show (k:ℝ) ≤ 8100 by linarith)⟩)

theorem finite_sum135 (f : ℤ → ℂ) :
    HasSum (fun k => if k ∈ retained135 then f k else 0) (∑ k ∈ retained135, f k) := by
  have h := hasSum_sum_of_ne_finset_zero (L := .unconditional _) (s:=retained135)
    (f:=fun k => if k ∈ retained135 then f k else (0:ℂ))
    (fun _ hk => if_neg hk)
  rwa [Finset.sum_congr (s₂:=retained135) (g:=f) rfl (fun k hk => if_pos hk)] at h

end Wits.Gaussian.V13.FixedPath
