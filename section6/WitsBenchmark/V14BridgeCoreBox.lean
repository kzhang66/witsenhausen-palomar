/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCoreProbe_M
public import WitsBenchmark.V13EndPathKRange

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference V13.FixedPath
set_option maxHeartbeats 7200000
set_option maxRecDepth 10000
variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13} {T : ℝ → ℝ}

/-- The switch comparison can be coarser than the phase and weighted-radius
    estimates needed for the final three action guarantees. -/
structure Box (θ : ℝ) (v : Fin 14 → ℝ) : Prop where
  phase : |θ-pinned| ≤ 3.45e-8
  shift : ∀ i, |v i| ≤ 0.00189
  first : v 0 = 0
  pin : v 7 = 0
  last : v 13 = 0

theorem Box.small (b : Box θ v) : |θ-pinned| ≤ 0.000000035 :=
  b.phase.trans (by norm_num)
theorem Box.smallV (b : Box θ v) (j : Fin 14) : |v j| ≤ 0.002 :=
  (b.shift j).trans (by norm_num)
theorem Box.ordered (b : Box θ v) : StrictMono (displaced θ v) :=
  Fin.strictMono_iff_lt_succ.mpr (proper_interval b.small b.smallV)

def Inner (i : Fin 13) := i ≠ 0 ∧ i ≠ 12
def lo (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) := displaced θ v i.castSucc
def hi (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) := displaced θ v i.succ

theorem reference_spacing (h : Inner i) :
    6.5 ≤ cutRef i.succ - cutRef i.castSucc ∧
    cutRef i.succ - cutRef i.castSucc ≤ 8.45 ∧
    |(cutRef i.castSucc + cutRef i.succ)/2| ≤ 36.8 := by
  have hd : ∀ k : Fin 13, k ≠ 0 → k ≠ 12 →
      65*(arcScale:ℤ) ≤ (cutZ k.succ-cutZ k.castSucc)*10 ∧
      (cutZ k.succ-cutZ k.castSucc)*100 ≤ 845*(arcScale:ℤ) ∧
      -736*(arcScale:ℤ) ≤ (cutZ k.succ+cutZ k.castSucc)*10 ∧
      (cutZ k.succ+cutZ k.castSucc)*10 ≤ 736*(arcScale:ℤ) := by decide +kernel
  obtain ⟨ha,hb,hc,hd⟩ := hd i h.1 h.2
  have ha' : 65*(arcScale:ℝ) ≤ ((cutZ i.succ:ℝ)-cutZ i.castSucc)*10 := by exact_mod_cast ha
  have hb' : ((cutZ i.succ:ℝ)-cutZ i.castSucc)*100 ≤ 845*(arcScale:ℝ) := by exact_mod_cast hb
  have hc' : -736*(arcScale:ℝ) ≤ ((cutZ i.succ:ℝ)+cutZ i.castSucc)*10 := by exact_mod_cast hc
  have hd' : ((cutZ i.succ:ℝ)+cutZ i.castSucc)*10 ≤ 736*(arcScale:ℝ) := by exact_mod_cast hd
  rw [cutRef,cutRef,←sub_div,←add_div,le_div_iff₀ arith_scale,div_le_iff₀ arith_scale,
    abs_le,le_div_iff₀ (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num : (0:ℝ)<2),
    le_div_iff₀ arith_scale,div_le_iff₀ arith_scale]
  exact ⟨by linarith only [ha'],by linarith only [hb'],by linarith only [hc'],by linarith only [hd']⟩

theorem Box.spacing (b : Box θ v) (h : Inner i) :
    0.2 < hi θ v i - lo θ v i ∧ hi θ v i - lo θ v i ≤ 8.5 ∧
    |(lo θ v i + hi θ v i)/2| ≤ 36.9 := by
  obtain ⟨hw,hb,hm⟩ := reference_spacing h
  have hu := abs_le.mp (cut_displacement b.small b.smallV i.castSucc)
  have ht := abs_le.mp (cut_displacement b.small b.smallV i.succ)
  unfold lo hi
  rw [abs_le] at hm ⊢
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem Box.edge_centers (b : Box θ v) :
    -44.93 ≤ phaseCenter θ 0 ∧ phaseCenter θ 12 ≤ 44.93 := by
  have h := center_drift b.small 0
  have k := center_drift b.small 12
  rw [centerRef,show centerN 0 = 4219865245248359439200 by decide +kernel] at h
  rw [centerRef,show centerN 12 = 75780134754751853474400 by decide +kernel] at k
  norm_num [arcScale,abs_le] at h k
  constructor <;> linarith

end Wits.Gaussian.V14.Inward.Reach
