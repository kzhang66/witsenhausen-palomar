/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingEntryScreen
public import WitsBenchmark.V14SavingApply

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

open PacketEstimate
variable {i j : ℝ}

def gapMin (j α : ℝ) := (j+α)/40-min 0.175 (0.042*((j+1)/40))

theorem entry_jump (he : Geo.Exterior f T a b r)
    (hr : Regular f a l r) (hl : l ≤ a)
    (hc : EntryGrid a (r-a) (T r-r) V i j α k) :
    gapMin j α ≤ T r-leftSignal T r := by
  let F := inverseBranch f a
  have ha : a < r := by linarith only [he.distance.1]
  have hs : Icc a r ⊆ Icc l r := Icc_subset_Icc hl le_rfl
  have hd : ∀ x ∈ Icc a r, DifferentiableAt ℝ F x :=
    fun x hx => (hr x (hs hx)).1.differentiableAt
  obtain ⟨y,hy,hh⟩ := exists_hasDerivAt_eq_slope F (deriv F) ha
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hd z (Ioo_subset_Icc_self hz)).hasDerivAt)
  have hm : deriv F y < 0.042 := (hr y (hs (Ioo_subset_Icc_self hy))).2.2.2.2
  rw [hh,div_lt_iff₀ (sub_pos.mpr ha)] at hm
  unfold F at hm
  rw [he.left,he.fixed] at hm
  have hu := (abs_lt.mp (hr r ⟨hl.trans ha.le,le_rfl⟩).2.1).2
  rw [he.left] at hu
  have hv : leftSignal T r-a ≤ min 0.175 (0.042*((j+1)/40)) :=
    le_min hu.le (by linarith only [hm,hc.q_mem.2])
  unfold gapMin
  linarith only [hv,hc.q_mem.1,hc.D_mem.1]

def leftGrid (i j : ℝ) := 4+i/10+j/40

theorem entry_source (hc : EntryGrid a (r-a) (u-r) V i j α k) :
    r ∈ Ico (leftGrid i j) (leftGrid i j+0.125) ∧
    (α+1)/40 ≤ (201:ℝ)/40 ∧ u-r ≤ (α+1)/40 ∧
    V ∈ Ico (k/100) ((k+1)/100) := by
  unfold leftGrid
  exact ⟨⟨by linarith only [hc.a_mem.1,hc.q_mem.1],by linarith only [hc.a_mem.2,hc.q_mem.2]⟩,
    by linarith only [hc.D_index.2],by linarith only [hc.D_mem.2],
    by linarith only [hc.V_mem.1],by linarith only [hc.V_mem.2]⟩

end Wits.Gaussian.V14.Saving
