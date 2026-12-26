/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewActionsEntry
public import WitsBenchmark.V14BridgeCoreTheorem_T
public import WitsBenchmark.V14PhaseNodes
public import WitsBenchmark.V14PhaseMassChecked
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Arc.Ledger Trace
open Reach
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
variable {d : Fin 12 → ℝ} {T : ℝ → ℝ} {θ x y r a b u v : ℝ} {z : Fin 14 → ℝ}

/-- The terminal outbound derivative need not be supplied. The existing
    half-unit bound on the range of the terminal signal suffices here. -/
def leftChange (i : Fin 6) := 0.042*(span i+width i)
def rightChange (i : Fin 6) := if i = 5 then (0.037:ℝ) else leftChange i
def transport (i : Fin 6) := probeError i + 0.04*(span i+width i)

theorem room (i : Fin 6) :
    leftChange i + rightChange i + 2*transport i + rounding i < heightError i := by
  unfold rightChange
  fin_cases i <;> split <;> try contradiction
  all_goals norm_num [leftChange,rightChange,transport,span,width,rounding,probeError,heightError,Matrix.cons_val]

theorem inward_change {i : Fin 6} (hh : slope T (r-0.21) r)
    (hr : Tendsto T (𝓝[<] r) (𝓝 u))
    (hx : x < r) (hl : r - x ≤ span i+width i) :
    |u-T x| ≤ leftChange i := by
  have hk : x ∈ Ioo (r-0.21) r :=
    ⟨by linarith only [hl,(sample_table i).2.1,(cut_range i).2.2],hx⟩
  apply le_of_tendsto (hr.sub_const (T x)).abs
  filter_upwards [Ioo_mem_nhdsLT hx] with y hy
  have hm := hh.diff (show y ∈ Ioo (r-0.21) r from ⟨hk.1.trans hy.1,hy.2⟩) hk
  rw [abs_of_pos (sub_pos.mpr hy.1)] at hm
  unfold leftChange
  linarith only [hm,hl,hy.2]

theorem outward_change {i : Fin 6} (hh : slope T r (r+0.21))
    (hr : Tendsto T (𝓝[>] r) (𝓝 v))
    (hy : r < y) (hl : y-r ≤ span i+width i) :
    |v-T y| ≤ leftChange i := by
  have hk : y ∈ Ioo r (r+0.21) :=
    ⟨hy,by linarith only [hl,(sample_table i).2.1,(cut_range i).2.2]⟩
  apply le_of_tendsto (hr.sub_const (T y)).abs
  filter_upwards [Ioo_mem_nhdsGT hy] with x hx
  have hm := hh.diff (show x ∈ Ioo r (r+0.21) from ⟨hx.1,hx.2.trans hk.2⟩) hk
  rw [abs_of_neg (sub_neg.mpr hx.2)] at hm
  unfold leftChange
  linarith only [hm,hl,hx.1]

theorem terminal_change (hh : Seed T r a) (hr : Tendsto T (𝓝[>] r) (𝓝 v))
    (hy : r < y) (hy' : y < r+0.5) (hz : y < 49.4) :
    |v-T y| ≤ 0.037 := by
  have h₀ := hh.lower y ⟨hy,hz⟩
  have h₁ := hh.close y ⟨hy,hy'⟩
  apply le_of_tendsto (hr.sub_const (T y)).abs
  filter_upwards [Ioo_mem_nhdsGT hy] with x hx
  have h₂ := hh.lower x ⟨hx.1,hx.2.trans hz⟩
  have h₃ := hh.close x ⟨hx.1,hx.2.trans hy'⟩
  rw [abs_le]
  constructor <;> linarith only [h₀,h₁,h₂,h₃]

theorem sample_to_reference (i : Fin 6) (j : Fin 7) (hx : x ∈ Ioo (sourcePiece j).1 (sourcePiece j).2.1)
    (he : cut i ∈ Icc (sourcePiece j).1 (sourcePiece j).2.1)
    (h₀ : |x-cut i| ≤ span i+width i) (hp : |choose tail pieces x - T x| < probeError i) :
    |T x-branch (sourcePiece j) (cut i)| < transport i := by
  rw [chosen _ hx,abs_sub_comm] at hp
  have hk := branch_change (piece_safe j) (Ioo_subset_Icc_self hx) he
  apply (abs_sub_le _ (branch (sourcePiece j) x) _).trans_lt
  unfold transport
  linarith only [hp,hk,h₀]

theorem entry_height (ht : T ∈ classical.canonical) (h : Entry T θ z a b)
    (hd : narrow (Arc.offset θ z)) (hc : clean T (Arc.offset θ z)) (s : Bool) (i : Fin 6) :
    |gain T (Arc.offset θ z) s i - target i| < heightError i := by
  have g := box_of_budget h.price h.zero h.pin h.last
  let d := Arc.offset θ z
  obtain ⟨u,v,hl,hr,he⟩ := traces_actual ht s (location d s i)
  obtain ⟨⟨x,hx,hex⟩,⟨y,hy,hey⟩⟩ := nearby_samples hd hc s i
  obtain ⟨h₁,h₂,h₃,h₄⟩ := junction i
  have ha := abs_le.mp (location_close hd s i)
  have hb := (abs_nonneg _).trans (location_close hd s i)
  have hp : span i + width i ≤ 0.21 := by
    linarith only [(sample_table i).2.1,(cut_range i).2.2]
  have hx₀ : x < cut i ∧ x < location d s i := lt_min_iff.mp hx.2
  have hy₀ : cut i < y ∧ location d s i < y := max_lt_iff.mp hy.1
  have hx₁ : cut i - x ≤ span i + width i ∧ location d s i - x ≤ span i + width i := by
    have hh := hx.1
    rw [left,min_def] at hh
    split at hh <;> constructor <;> linarith only [hh,ha.1,ha.2,hb]
  have hy₁ : y - cut i ≤ span i + width i ∧ y - location d s i ≤ span i + width i := by
    have hh := hy.2
    rw [right,max_def] at hh
    split at hh <;> constructor <;> linarith only [hh,ha.1,ha.2,hb]
  have hx₂ := sample_to_reference i i.castSucc
    (show x ∈ Ioo _ _ from ⟨by linarith only [(piece_room i).1,hx₁.1,hp],hx₀.1.trans_eq h₂.symm⟩)
    ⟨h₃.le,h₂.ge⟩ (by rw [abs_of_neg (sub_neg.mpr hx₀.1),neg_sub];exact hx₁.1) hex
  have hy₂ := sample_to_reference i i.succ
    (show y ∈ Ioo _ _ from ⟨h₁.trans_lt hy₀.1,by linarith only [(piece_room i).2,hy₁.1,hp]⟩)
    ⟨h₁.le,h₄.le⟩ (by rw [abs_of_pos (sub_pos.mpr hy₀.1)];exact hy₁.1) hey
  have hx₃ := inward_change (innerSlope g h.smooth s i) hl hx₀.2 hx₁.2
  have hy₃ : |v-outward T s y| ≤ rightChange i := by
    rw [rightChange]
    split
    next hi =>
      subst i
      exact terminal_change (outerSeed h s) hr hy₀.2
        (by linarith only [hy₁.2,hp]) (by linarith only [hy₁.1,hp,(cut_range 5).2.1])
    next hi => exact outward_change (outerSlope g h.smooth s i hi) hr hy₀.2 hy₁.2
  have hh := abs_le.mp (refHeight_error i)
  unfold refHeight at hh
  change |(T (mirror s (location d s i)) - leftSignal T (mirror s (location d s i))) - _| < _
  rw [← he,abs_lt]
  constructor <;> linarith only [(abs_lt.mp hx₂).1,(abs_lt.mp hx₂).2,(abs_lt.mp hy₂).1,
    (abs_lt.mp hy₂).2,(abs_le.mp hx₃).1,(abs_le.mp hx₃).2,(abs_le.mp hy₃).1,
    (abs_le.mp hy₃).2,hh.1,hh.2,room i]

end Wits.Gaussian.V14.Inward.Jumps
