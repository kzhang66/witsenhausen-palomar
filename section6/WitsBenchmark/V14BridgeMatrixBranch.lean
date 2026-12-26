/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeMatrixGrid

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
variable {a b : ℝ}
open Trace Gain MatrixProof
/-- Extend a single continuous branch to the right endpoint from below. -/
def pieceAt (T : ℝ → ℝ) (b : ℝ) (x : ℝ) := if x = b then leftSignal T b else T x

theorem piece_inner (hx : x < b) : pieceAt T b x = T x := if_neg hx.ne

theorem piece_right (T : ℝ → ℝ) (b : ℝ) : pieceAt T b b = leftSignal T b := if_pos rfl

theorem piece_cont (ht : T ∈ classical.canonical) (hn : Next T a b) :
    ContinuousOn (pieceAt T b) (Icc a b) := by
  intro x hx
  rcases hx.2.eq_or_lt with h|h
  · subst x
    have hl : Tendsto T (𝓝[<] b) (𝓝 (leftSignal T b)) := (ordered_policy ht).tendsto_nhdsLT b
    have h₁ : ContinuousWithinAt (pieceAt T b) (Iio b) b := by
      unfold ContinuousWithinAt
      rw [piece_right]
      exact hl.congr' (eventually_mem_nhdsWithin.mono fun _ hy => (piece_inner hy).symm)
    exact (continuousWithinAt_Iio_iff_Iic.mp h₁).mono Icc_subset_Iic_self
  have he : pieceAt T b =ᶠ[𝓝 x] T := (gt_mem_nhds h).mono (fun _ hy => piece_inner hy)
  rcases hx.1.eq_or_lt with h₀|h₀
  · subst x
    have hc : ContinuousWithinAt T (Ici a) a := continuousWithinAt_Ioi_iff_Ici.mp (ht.2.2 a)
    exact (hc.mono Icc_subset_Ici_self).congr_of_eventuallyEq
      (he.filter_mono nhdsWithin_le_nhds) he.eq_of_nhds
  have h₁ := (next_cont ht hn).continuousAt (isOpen_Ioo.mem_nhds ⟨h₀,h⟩)
  exact (h₁.congr he.symm).continuousWithinAt

def stableOn (T : ℝ → ℝ) (a b : ℝ) :=
  ∀ᵐ x ∂Outer.Rows.cellLaw classical a b, T x ∈ highRisk T

theorem piece_branch (ht : T ∈ classical.canonical) (hn : Next T a b)
    (hc : stableOn T a b) : Outer.Branch (pieceAt T b) a b := by
  have hb := (bending_iff ht hn.1).mpr ⟨next_cont ht hn,hc⟩
  have hd := regular_cell ht (trace_mass ht) hb
  refine ⟨piece_cont ht hn,?_⟩
  intro x hx
  have he : pieceAt T b =ᶠ[𝓝 x] T := (gt_mem_nhds hx.2).mono (fun _ hy => piece_inner hy)
  have hf := (hd x hx).1.hasDerivAt.congr_of_eventuallyEq he
  refine ⟨hf.differentiableAt,?_⟩
  rw [hf.deriv]
  have hr := state_rate ht hb (trace_range ht hx)
  have hp : 0 < deriv (state T) (T x) := lt_of_lt_of_le (by norm_num) hr
  have hs := (Wits.Dual.analytic_state 0.04 (analytic_row ht) (T x)).differentiableAt.hasDerivAt
  have hi := hs.of_local_left_inverse (hd x hx).1.continuousAt hp.ne' (Eventually.of_forall (state_identity ht))
  exact ⟨by rw [hi.deriv];exact (inv_pos.mpr hp).le,(le_abs_self _).trans (hd x hx).2⟩

theorem piece_mean (T : ℝ → ℝ) (a b : ℝ) :
    Outer.intervalMean classical (pieceAt T b) a b = Outer.intervalMean classical T a b := by
  unfold Outer.intervalMean
  rw [←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo (fun _ hx => piece_inner hx.2)
end Wits.Gaussian.V14.Inward.Reach.Joint
