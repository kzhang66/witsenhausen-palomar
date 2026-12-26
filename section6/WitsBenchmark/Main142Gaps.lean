/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main142Jump

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
set_option maxRecDepth 50000
set_option maxHeartbeats 7000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a p q : ℝ}

/-- Only the location of the common cut is restricted. Its two neighbours
may lie outside the source interval of the search. -/
theorem physical_gap142 (ht : T ∈ classical.canonical)
    (pass : Passage classical T) (late : LaterOnly classical T)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    4.60 < T p-leftSignal T p ∧ T p-leftSignal T p ≤ μ T p q-μ T a p := by
  have he : T =ᵐ[classical.source] T := Filter.EventuallyEq.rfl
  have cut := (Wits.Gaussian.V14.Staircase.irremovable_iff ht he).mpr hp
  obtain ⟨w,v⟩ := pair ht pass (canonical_main T ht) late hw ha hp hq hn hm
  have hl : μ T a p ≤ leftSignal T p := w.mean_limits.2.1
  have hr : T p ≤ μ T p q := v.mean_limits.1
  refine ⟨?_,sub_le_sub hr hl⟩
  rcases le_or_gt 4 p with hc|hc
  · obtain ⟨_,_,c,beyond,_,_,_,_,_,_,all⟩ := passage_tail142 ht he pass late
    exact (all p ⟨⟨hc,by linarith only [hw.2,beyond]⟩,cut⟩).1
  have h := ((every_optimal_central_means ht.1 ht.2.1).2 p
    ⟨by linarith only [hw.1],by linarith only [hc]⟩ cut).2.1 (leftSignal T p) (T p)
      ((Wits.Gaussian.V14.Staircase.side_limits_iff ht he).mpr ⟨rfl,rfl⟩)
  exact lt_trans (by norm_num) h.1

theorem actual_gap142 (pass : ∀ V ∈ classical.canonical, Passage classical V)
    (late : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    Actual (fun y => 4.60 < y.g) := by
  intro T ht a p q hw ha hp hq hn hm
  obtain ⟨jump,mean⟩ := physical_gap142 ht (pass T ht) (late T ht) hw ha hp hq hn hm
  exact jump.trans_le mean

/-- The upper edge of cell 199 is exactly 4.60. Strictness excludes this
edge even though adjacent closed cells share endpoints. -/
theorem gap_cells142 (pass : ∀ V ∈ classical.canonical, Passage classical V)
    (late : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    Actual (fun y => ∀ d : Mark, d.tracks y → 200 ≤ d.gap) := by
  intro T ht a p q hw ha hp hq hn hm d hd
  have low : 4.60 < μ T p q - μ T a p :=
    actual_gap142 pass late T ht a p q hw ha hp hq hn hm
  have high : μ T p q - μ T a p ≤ (2101+(d.gap:ℝ))/500 := hd.2.2.2
  have gt : (199:ℝ) < d.gap := by linarith only [low,high]
  have big : 199 < d.gap := by exact_mod_cast gt
  omega

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
