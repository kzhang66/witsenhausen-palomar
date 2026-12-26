/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgePhaseRadius
public import WitsBenchmark.V14BridgeSixOffBand
public import WitsBenchmark.V14BridgeCleanAlignment

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open ClassicalBounds ClassicalBounds.Strips
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500

def localZ (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  2*(x-phaseCut θ i.castSucc)/phaseLength θ i-1
def cellSeries (θ : ℝ) (i : Fin 13) (z : ℝ) :=
  ∑ k : Fin 11, arcSeries (coeffRow i k) (phaseVar θ)*cheb k.val z
def realSignal (θ : ℝ) (i : Fin 13) (x : ℝ) := cellSeries θ i (localZ θ i x)

def freeIndex (k : Fin 11) : Fin 14 :=
  if k.val < 6 then ⟨k.val+1, by omega⟩ else ⟨k.val+2, by omega⟩
def lifted (v : Fin 14 → ℝ) (i : Fin 13) :=
  ∑ k : Fin 11, ((atIndex (liftRows i) k.val:ℝ)/liftScale)*v (freeIndex k)
def raised (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (x : ℝ) :=
  realSignal θ i x + lifted v i

open Reference
variable {θ : ℝ} {v : Fin 14 → ℝ} {T : ℝ → ℝ} {l : ℝ → Fin 13}

def adjustment (v : Fin 14 → ℝ) (l : ℝ → Fin 13) := mid.indicator (fun x => lifted v (l x))
def residualD (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) (l : ℝ → Fin 13) :=
  mid.indicator (fun x => T x - raised θ v (l x) x)
def Wcost (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) (l : ℝ → Fin 13) :=
  rms classical.source (residualD T θ v l)

/-- Remaining cell tests. The first three concern modeling on the central
    interval. The lift energy and polynomial comparison are explicit inputs.
    The last comparison uses no value of the unknown optimizer. -/
structure Cells (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) (l : ℝ → Fin 13) : Prop where
  sig : Measurable (residualD T θ v l)
  sq : Integrable (fun x => residualD T θ v l x ^ 2) classical.source
  labels : Measurable l
  lift_energy : (∫ x, adjustment v l x ^ 2 ∂classical.source) ≤ 6.24/0.99 * Vcost θ v ^ 2
  poly : |θ-pinned| ≤ 1.02e-9 → narrow (offset θ v) →
    ∀ᵐ x ∂classical.source, x ∈ mid \ moved (align (offset θ v)) →
        |I94 x-realSignal θ (l x) x| ≤ (3e-13+1.42*1.02e-9) + farCharge x

theorem adjustment_square (v : Fin 14 → ℝ) (hl : Measurable l) :
    Measurable (adjustment v l) ∧ Integrable (fun x => adjustment v l x ^ 2) classical.source := by
  have hm : Measurable (adjustment v l) :=
    ((measurable_of_finite (lifted v)).comp hl).indicator mid_meas
  refine ⟨hm,?_⟩
  let M := ∑ i, lifted v i ^ 2
  apply (integrable_const M).mono' (hm.pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),adjustment]
  by_cases h : x ∈ mid
  · rw [indicator_of_mem h]
    exact Finset.single_le_sum (f:=fun i => lifted v i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (l x))
  rw [indicator_of_notMem h,zero_pow (by decide : 2 ≠ 0)]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem clean_of_cells (ht : T ∈ classical.canonical) (hc : Cells T θ v l)
    (hθ : |θ-pinned| ≤ 1.02e-9)
    (hs : Fine.size (Vcost θ v) (Wcost T θ v l) ≤ 2.344e-12) :
    narrow (offset θ v) ∧ clean T (offset θ v) := by
  have hd := narrow_for_phase hθ hs
  refine ⟨hd,?_⟩
  have hr := (Real.sqrt_le_iff.mp hs).2
  have hq : Bound classical.source (adjustment v l) 6e-12 := by
    obtain ⟨hm,hi⟩ := adjustment_square v hc.labels
    exact ⟨hm,hi,by linarith only [hr,hc.lift_energy,sq_nonneg (Wcost T θ v l)]⟩
  have hw : Bound classical.source (residualD T θ v l) 2.344e-12 := by
    refine ⟨hc.sig,hc.sq,?_⟩
    have he : Wcost T θ v l ^ 2 = ∫ x, residualD T θ v l x ^ 2 ∂classical.source :=
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    rw [← he]
    exact (le_add_of_nonneg_left (sq_nonneg (Vcost θ v))).trans hr
  have hg := (hw.add hq (by norm_num) (by norm_num)).weaken
    (b:=4*2.79e-12) (by norm_num) (by norm_num)
  apply off_bound ht hd hg
  filter_upwards [hc.poly hθ hd] with x hx
  intro h
  rw [residualD,adjustment,indicator_of_mem h.1,indicator_of_mem h.1,raised,sub_add_eq_sub_sub,sub_add_cancel]
  rw [abs_sub_comm (T x)]
  linarith only [abs_sub_le (I94 x) (realSignal θ (l x) x) (T x),hx h]

end Wits.Gaussian.V14.Inward.Arc
