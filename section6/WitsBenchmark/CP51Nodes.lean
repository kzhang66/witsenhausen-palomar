/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP51Narrow_T
public import WitsBenchmark.CP51Zero

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 Interpolation
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 25000
set_option Elab.async false
variable {p : Parameters} {θ : ℝ}

theorem phase_arg (s : ℝ) : argument (phasePoint s) = Real.cos s := by
  change (phase + 0.004 * Real.cos s - phase) / 0.004 = Real.cos s
  ring

/-- Some phase nodes lie outside the smaller coordinate interval used by
    nominal_width. We check all the original cut polynomials up to |t| = 1. -/
theorem full_phase_width (s : ℝ) (i : Cell) :
    6.58 < refcut (phasePoint s) i.succ - refcut (phasePoint s) i.castSucc := by
  have check : ∀ j : Cell, Outer.lower phaseB 10000 65800
      (minus (cuts j.succ) (cuts j.castSucc)) = true := by decide +kernel
  have ht := Real.abs_cos_le_one s
  have h := lower_curve (by decide) (by norm_num [phaseB,Axis.value])
    (ht.trans (by norm_num [phaseB,Axis.value])) (ht.trans (by norm_num)) (check i)
  rw [curve_minus] at h
  simp only [refcut,location,phase_arg]
  refine lt_of_eq_of_lt ?_ h
  norm_num

theorem full_energy_nonneg (p : Parameters) (s : ℝ) :
    0 ≤ originalEnergy p (phasePoint s) := by
  refine Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg ?_
    (fun x _ => mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg ..))
  exact sub_nonneg.mp (le_trans (by norm_num) (full_phase_width s i).le)

theorem all_jumps_nonneg (p : Parameters) (θ : ℝ) : 0 ≤ jumpEnergy p θ := by
  unfold jumpEnergy Weighted.normSq
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)

/-- A scalar phase approximation on the complex ellipse, with a separate
    bound for the real truncation error. -/
def PhaseApprox (a : ℝ → ℝ) (M ε : ℝ) : Prop :=
  ∃ F : ℂ → ℂ, Interpolation.Ellipse M 5 F ∧
    ∀ t ∈ Icc (0:ℝ) Real.pi, |a (phasePoint t)-(F (Real.cos t)).re| ≤ ε

theorem square_of_physical_nodes {a : ℝ → ℝ} {v : ℝ}
    (hna : ∀ s, 0 ≤ a (phasePoint s))
    (hp : PhaseApprox a 1e15 1e-33)
    (hn : ∀ j : ℕ, j ≤ 70 → a (phasePoint (node 70 j)) ≤ v) :
    ∃ f, SquareInput a v f := by
  obtain ⟨F,hF,he⟩ := hp
  refine ⟨_,hF.expands,?_,he⟩
  intro j hj
  refine ⟨Real.sqrt (a (phasePoint (node 70 j))),?_⟩
  rw [Real.sq_sqrt (hna _),abs_sub_comm]
  exact ⟨hn j hj,(he _ (node_angle (by decide) hj)).trans (by norm_num)⟩

def onCell (p : Parameters) (i : Cell) (θ z : ℝ) :=
  originalG p θ i (inCell i 1.15 θ z)

/-- Only 25 separate phase approximations are needed per cell. -/
theorem point_transfer (i : Cell) (k : ℕ)
    (hp : PhaseApprox (fun u => onCell p i u (node 24 k)) 1e5 1e-30)
    (hn : ∀ j : ℕ, j ≤ 70 →
      |onCell p i (phasePoint (node 70 j)) (node 24 k)| ≤ 1.2e-12)
    (ht : |θ-phase| ≤ 0.002) : |onCell p i θ (node 24 k)| ≤ 5e-12 := by
  obtain ⟨t,hπ,rfl⟩ := phase_coordinate ht
  obtain ⟨F,hF,he⟩ := hp
  let f (u : ℝ) := (F (Real.cos u)).re
  have hm (j : ℕ) (hj : j ≤ 70) : |f (node 70 j)| ≤ 1.2e-12 + 1e-30 := by
    have hm : |onCell p i (phasePoint (node 70 j)) (node 24 k) - f (node 70 j)| ≤ 1e-30 :=
      he _ (node_angle (by decide) hj)
    rw [abs_sub_comm] at hm
    obtain ⟨l,r⟩ := abs_le.mp (hn j hj)
    obtain ⟨a,b⟩ := abs_le.mp hm
    exact abs_le.mpr ⟨by linarith only [a,l],by linarith only [r,b]⟩
  have h := transfer (norm70 hπ) (by norm_num) hm
    ((error_from_modes (by decide : 0<70) hπ (by norm_num) (by norm_num) hF.expands).trans
      remainder5_70.le) (he t hπ)
  exact h.trans (by norm_num)

/-- Body of the cell interpolation estimate. The analytic input is only needed
    at the target phase. The phase interpolation has already run at 25 nodes. -/
theorem cell_from_nodes (i : Cell)
    (hp : ∀ k : ℕ, k ≤ 24 →
      PhaseApprox (fun u => onCell p i u (node 24 k)) 1e5 1e-30)
    (hn : ∀ k : ℕ, k ≤ 24 → ∀ j : ℕ, j ≤ 70 →
      |onCell p i (phasePoint (node 70 j)) (node 24 k)| ≤ 1.2e-12)
    (ht : |θ-phase| ≤ 0.002)
    (hc : ∀ z ∈ Icc (0:ℝ) Real.pi,
      |onCell p i θ z - interp 24 (onCell p i θ) z| ≤ 1e-13)
    (x : ℝ) (hx : x ∈ enlarged θ i) : |originalG p θ i x| < 5e-11 := by
  obtain ⟨z,hz,rfl⟩ := cell_coordinate ht (q:=1.15) (by norm_num) i x hx
  have h := transfer (f:=onCell p i θ) (norm24 hz) (by norm_num : (0:ℝ) ≤ 5e-12)
    (fun k hk => point_transfer i k (hp k hk) (hn k hk) ht) (hc z hz)
    (show |onCell p i θ z - onCell p i θ z| ≤ 0 by simp)
  exact h.trans_lt (by norm_num)

structure PhysicalNodes (p : Parameters) : Prop where
  energy : ∀ j : ℕ, j ≤ 70 → originalEnergy p (phasePoint (node 70 j)) ≤ 3e-30
  jumps : ∀ j : ℕ, j ≤ 70 → jumpEnergy p (phasePoint (node 70 j)) ≤ 1.5e-31
  strips : ∀ i : Cell, ∀ k : ℕ, k ≤ 24 → ∀ j : ℕ, j ≤ 70 →
    |onCell p i (phasePoint (node 70 j)) (node 24 k)| ≤ 1.2e-12

structure PhaseApproximations (p : Parameters) : Prop where
  energy : PhaseApprox (originalEnergy p) 1e15 1e-33
  jumps : PhaseApprox (jumpEnergy p) 1e15 1e-33
  strips : ∀ i : Cell, ∀ k : ℕ, k ≤ 24 →
    PhaseApprox (fun u => onCell p i u (node 24 k)) 1e5 1e-30

def CellError (p : Parameters) (θ : ℝ) : Prop :=
  ∀ i : Cell, ∀ z ∈ Icc (0:ℝ) Real.pi,
    |onCell p i θ z - interp 24 (onCell p i θ) z| ≤ 1e-13

theorem nominal_from_nodes (hp : PhaseApproximations p) (hn : PhysicalNodes p)
    (ht : |θ-phase| ≤ 0.002) (hc : CellError p θ) : NominalTests p θ := by
  obtain ⟨f,hf⟩ := square_of_physical_nodes (full_energy_nonneg p) hp.energy hn.energy
  obtain ⟨g,hg⟩ := square_of_physical_nodes (fun s => all_jumps_nonneg p (phasePoint s)) hp.jumps hn.jumps
  obtain ⟨t,hπ,rfl⟩ := phase_coordinate ht
  exact ⟨hf.estimate le_rfl hπ,hg.estimate (by norm_num) hπ,
    fun i => cell_from_nodes i (hp.strips i) (hn.strips i) ht (hc i)⟩

theorem scalar_from_nodes (hσ : p.σ = 5) (hp : PhaseApproximations p) (hn : PhysicalNodes p)
    (hc : ∀ θ, |θ-phase| ≤ 0.00026 → CellError p θ)
    (hi : ∀ θ c, |θ-phase| ≤ 0.00026 → Moved c (refcut θ) →
      (∃ i, diffcut c θ i ≠ 0) → Enclosure p θ c) :
    ∀ θ c, |θ-phase| ≤ 0.00026 → Moved c (refcut θ) → required p θ c ≤ available p θ c :=
  scalar_on_region hσ
    (fun _ ht => nominal_from_nodes hp hn (ht.trans (by norm_num)) (hc _ ht))
    (fun _ _ ht hm => enclosure_of_nonzero hm (hi _ _ ht hm))

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end
