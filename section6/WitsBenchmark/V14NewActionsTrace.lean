/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewActionsWindows
public import Wits.GainGaps
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Central Arc.Ledger
set_option maxHeartbeats 8000000
set_option maxRecDepth 14000
set_option Elab.async false
variable {d : Fin 12 → ℝ} {T : ℝ → ℝ} {x y a b r u v : ℝ}

/-- Local information on open segments.  Neither a jump nor its height is part
    of this condition, and no requirement is made on values at a switch. -/
def slow (U : ℝ → ℝ) (a b : ℝ) :=
  ∀ x ∈ Ioo a b, DifferentiableAt ℝ U x ∧ |deriv U x| ≤ 0.074

def regular (T : ℝ → ℝ) (d : Fin 12 → ℝ) (s : Bool) (i : Fin 6) :=
  slow (outward T s) (left d s i - span i) (location d s i) ∧
  slow (outward T s) (location d s i) (right d s i + span i)

theorem slow.diff (h : slow T a b) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    |T x - T y| ≤ 0.074 * |x-y| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Ioo a b).norm_image_sub_le_of_norm_deriv_le (f:=T) (C:=0.074)
      (fun z hz => (h z hz).1) (fun z hz => by rw [Real.norm_eq_abs];exact (h z hz).2) hy hx

theorem slow.bound {F : Filter ℝ} [F.NeBot] (h : slow T a b) (hx : x ∈ Ioo a b)
    (hb : Ioo a b ∈ F) (hr : Tendsto id F (𝓝 r)) (hu : Tendsto T F (𝓝 u)) :
    |u - T x| ≤ 0.074*|r-x| := by
  refine le_of_tendsto_of_tendsto (hu.sub_const (T x)).abs
    ((hr.sub_const x).abs.const_mul (0.074:ℝ)) ?_
  filter_upwards [hb] with z hz
  exact h.diff hz hx

theorem piece_safe (i : Fin 7) : safePiece (sourcePiece i) := by
  fin_cases i
  · exact safe0
  · exact safe1
  · exact safe2
  · exact safe3
  · exact safe4
  · exact safe5
  exact safe6

theorem piece_room (i : Fin 6) :
    (sourcePiece i.castSucc).1 < cut i - 0.21 ∧ cut i + 0.21 < (sourcePiece i.succ).2.1 := by
  fin_cases i
  · change pc0.1 < pc1.1 - 0.21 ∧ pc1.1 + 0.21 < pc1.2.1
    norm_num [pc0,pc1]
  · change pc1.1 < pc2.1 - 0.21 ∧ pc2.1 + 0.21 < pc2.2.1
    norm_num [pc1,pc2]
  · change pc2.1 < pc3.1 - 0.21 ∧ pc3.1 + 0.21 < pc3.2.1
    norm_num [pc2,pc3]
  · change pc3.1 < pc4.1 - 0.21 ∧ pc4.1 + 0.21 < pc4.2.1
    norm_num [pc3,pc4]
  · change pc4.1 < pc5.1 - 0.21 ∧ pc5.1 + 0.21 < pc5.2.1
    norm_num [pc4,pc5]
  change pc5.1 < pc6.1 - 0.21 ∧ pc6.1 + 0.21 < pc6.2.1
  norm_num [pc5,pc6]

def traceError (i : Fin 6) := probeError i + 0.12*(span i + width i)

theorem one_trace (i : Fin 6) (j : Fin 7) (hx : x ∈ Ioo (sourcePiece j).1 (sourcePiece j).2.1)
    (he : cut i ∈ Icc (sourcePiece j).1 (sourcePiece j).2.1)
    (h₀ : |x-cut i| ≤ span i+width i) (h₁ : |r-x| ≤ span i+width i)
    (hp : |choose tail pieces x - T x| < probeError i)
    (hs : |u-T x| ≤ 0.074*|r-x|) :
    |u-branch (sourcePiece j) (cut i)| < traceError i := by
  rw [chosen _ hx,abs_sub_comm] at hp
  have hk := branch_change (piece_safe j) (Ioo_subset_Icc_self hx) he
  have hm := abs_sub_le u (T x) (branch (sourcePiece j) x)
  have hn := abs_sub_le u (branch (sourcePiece j) x) (branch (sourcePiece j) (cut i))
  unfold traceError
  linarith only [hs,hp,hk,hm,hn,h₀,h₁,abs_nonneg (x-cut i)]

theorem traces (hd : narrow d) (hc : clean T d) (s : Bool) (i : Fin 6)
    (hs : regular T d s i)
    (hl : Tendsto (outward T s) (𝓝[<] (location d s i)) (𝓝 u))
    (hr : Tendsto (outward T s) (𝓝[>] (location d s i)) (𝓝 v)) :
    |u-branch (sourcePiece i.castSucc) (cut i)| < traceError i ∧
    |v-branch (sourcePiece i.succ) (cut i)| < traceError i := by
  obtain ⟨⟨x,hx,hex⟩,⟨y,hy,hey⟩⟩ := nearby_samples hd hc s i
  obtain ⟨h₁,h₂,h₃,h₄⟩ := junction i
  have ha := abs_le.mp (location_close hd s i)
  have hb := (abs_nonneg _).trans (location_close hd s i)
  have hp : span i + width i ≤ 0.21 := by
    linarith only [(sample_table i).2.1,(cut_range i).2.2]
  have hx₀ : x < cut i ∧ x < location d s i := lt_min_iff.mp hx.2
  have hy₀ : cut i < y ∧ location d s i < y := max_lt_iff.mp hy.1
  have hx₁ : cut i - (span i + width i) ≤ x ∧ location d s i - (span i + width i) ≤ x := by
    have hh := hx.1
    rw [left,min_def] at hh
    split at hh <;> constructor <;> linarith only [hh,ha.1,ha.2,hb]
  have hy₁ : y ≤ cut i + (span i + width i) ∧ y ≤ location d s i + (span i + width i) := by
    have hh := hy.2
    rw [right,max_def] at hh
    split at hh <;> constructor <;> linarith only [hh,ha.1,ha.2,hb]
  have hxl : x ∈ Ioo (left d s i - span i) (location d s i) := ⟨hx.1,hx₀.2⟩
  have hyr : y ∈ Ioo (location d s i) (right d s i + span i) := ⟨hy₀.2,hy.2⟩
  have h₅ := hs.1.bound hxl (Ioo_mem_nhdsLT (hxl.1.trans hxl.2)) nhdsWithin_le_nhds hl
  have h₆ := hs.2.bound hyr (Ioo_mem_nhdsGT (hyr.1.trans hyr.2)) nhdsWithin_le_nhds hr
  constructor
  · refine one_trace i i.castSucc ?_ ⟨h₃.le,h₂.ge⟩ ?_ ?_ hex h₅
    · exact ⟨by linarith only [(piece_room i).1,hx₁.1,hp],hx₀.1.trans_eq h₂.symm⟩
    · rw [abs_of_neg (sub_neg.mpr hx₀.1)]
      linarith only [hx₁.1]
    rw [abs_of_pos (sub_pos.mpr hx₀.2)]
    linarith only [hx₁.2]
  refine one_trace i i.succ ?_ ⟨h₁.le,h₄.le⟩ ?_ ?_ hey h₆
  · exact ⟨h₁.trans_lt hy₀.1,by linarith only [(piece_room i).2,hy₁.1,hp]⟩
  · rw [abs_of_pos (sub_pos.mpr hy₀.1)]
    linarith only [hy₁.1]
  rw [abs_of_neg (sub_neg.mpr hy₀.2)]
  linarith only [hy₁.2]

end Wits.Gaussian.V14.Inward.Jumps
