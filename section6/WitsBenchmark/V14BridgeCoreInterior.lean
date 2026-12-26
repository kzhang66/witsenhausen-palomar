/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCoreBox
public import WitsBenchmark.V13EndPathKMeasurable

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference V13.FixedPath
set_option maxHeartbeats 4800000
set_option maxRecDepth 10000
variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13} {T : ℝ → ℝ}

def internalCost (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) :=
  ∑ i : Fin 13, if i = 0 ∨ i = 12 then 0 else
    cellError T (realSignal θ i) (lo θ v i) (hi θ v i)

structure Internal (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) : Prop where
  slopes : ∀ i, Inner i → slope T (lo θ v i) (hi θ v i)
  distance : Real.sqrt (internalCost T θ v) ≤ 3.65e-10

theorem energy_cell (h : Internal T θ v) (hn : Inner i) :
    cellError T (realSignal θ i) (lo θ v i) (hi θ v i) ≤ (3.65e-10:ℝ)^2 := by
  have hu := (Real.sqrt_le_iff.mp h.distance).2
  refine le_trans ?_ hu
  unfold internalCost
  let f := fun i : Fin 13 => if i = 0 ∨ i = 12 then 0 else
    cellError T (realSignal θ i) (lo θ v i) (hi θ v i)
  have h0 (k : Fin 13) : 0 ≤ f k := by
    unfold f
    split
    · exact le_rfl
    · exact integral_nonneg fun _ => sq_nonneg _
  have hp := Finset.single_le_sum (f:=f) (fun k _ => h0 k) (Finset.mem_univ i)
  rw [show f i = cellError T (realSignal θ i) (lo θ v i) (hi θ v i)
    from if_neg (not_or.mpr hn)] at hp
  exact hp

def midpoint (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) := (lo θ v i + hi θ v i)/2

theorem branch_limit (ht : T ∈ classical.canonical) (b : Box θ v)
    (h : Internal T θ v) (hn : Inner i) (hx : x ∈ Ioo (lo θ v i) (hi θ v i)) :
    |T x-T (midpoint θ v i)| ≤ 0.179 ∧ |T x-phaseCenter θ i| < 0.361 := by
  obtain ⟨hw,hb,hc⟩ := b.spacing hn
  have hp : Continuous (realSignal θ i) := by
    have hh := real_continuous θ (0:Fin 14 → ℝ) i
    have e : raised θ (0:Fin 14 → ℝ) i = realSignal θ i := by funext z;simp [raised,lifted]
    rwa [e] at hh
  refine uniform_interior ht hp hw hb hc (h.slopes i hn) (energy_cell h hn) ?_ _ hx
  intro y hy
  have hm : y ∈ Icc (displaced θ v i.castSucc) (displaced θ v i.succ) := by
    change y ∈ Icc (lo θ v i) (hi θ v i)
    exact ⟨by linarith only [hy.1,hw],by linarith only [hy.2,hw]⟩
  exact profile_deviation b.small ((extension_size b.small b.smallV hm).trans (by norm_num)) i

theorem interior_diameter (ht : T ∈ classical.canonical) (b : Box θ v)
    (h : Internal T θ v) (hn : Inner i) {y : ℝ}
    (hx : x ∈ Ioo (lo θ v i) (hi θ v i)) (hy : y ∈ Ioo (lo θ v i) (hi θ v i)) :
    |T x-T y| ≤ 0.358 :=
  (abs_sub_le _ (T (midpoint θ v i)) _).trans (by
    rw [abs_sub_comm (T (midpoint θ v i)) (T y)]
    linarith only [(branch_limit ht b h hn hx).1,(branch_limit ht b h hn hy).1])

end Wits.Gaussian.V14.Inward.Reach
