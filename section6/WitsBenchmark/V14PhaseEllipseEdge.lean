/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseCompare_M
public import WitsBenchmark.V14PhaseEllipseBulkError

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ y c x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

def movedCell (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) :=
  Icc (displaced θ v i.castSucc) (displaced θ v i.succ)

def edgeOf (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (c : ℝ) :=
  c = displaced θ v i.castSucc ∨ c = displaced θ v i.succ

theorem edge_closeness (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hc : c ∈ movedCell θ v i) (hx : x ∈ movedCell θ v i) (hd : |x-c| ≤ 0.01) :
    |raised θ v i c-raised θ v i x| ≤ 0.001 := by
  have hh (a) (ha : a ∈ movedCell θ v i) : ‖deriv (realSignal θ i) a‖ ≤ 0.065 := by
    rw [Real.norm_eq_abs]
    exact (extension_slope ht hv ha).le
  have h₁ : |realSignal θ i x-realSignal θ i c| ≤ 0.065*|x-c| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun a _ => (physical_slope θ i a).differentiableAt) hh (convex_Icc _ _) hc hx
  rw [raised,raised,add_sub_add_right_eq_sub,abs_sub_comm]
  linarith only [hd,h₁]

theorem edge_node (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (he : edgeOf θ v i c) :
    c ∈ movedCell θ v i ∧ ∃ j,
      moveX θ v i j ∈ movedCell θ v i ∧ |moveX θ v i j-c| ≤ 0.01 := by
  let l := displaced θ v i.castSucc
  let r := displaced θ v i.succ
  have hl : 6.57 < r-l := moved_width ht hv i
  have hu : r-l < 9.044 := mapped_span ht hv i
  have hp : 0 < r-l := by linarith only [hl]
  have hj (j : Fin 48) : moveX θ v i j = (r-l)/2 * ruleNode j + (r+l)/2 := rfl
  have hx (j : Fin 48) : moveX θ v i j ∈ movedCell θ v i := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (nodes_checked j).2
    change moveX θ v i j ∈ Icc l r
    exact ⟨by linarith only [hj j,mul_lt_mul_of_pos_left h₁ hp],
      by linarith only [hj j,mul_lt_mul_of_pos_left h₂ hp]⟩
  change c=l ∨ c=r at he
  change c ∈ Icc l r ∧ _
  rcases he with h|h
  · refine ⟨⟨h.ge,by linarith only [h,hl]⟩,0,hx 0,?_⟩
    have hm : l ≤ moveX θ v i 0 := (hx 0).1
    rw [abs_le]
    constructor <;> linarith only [h,hm,hu,hj 0,mul_lt_mul_of_pos_left extreme_nodes.1 hp]
  refine ⟨⟨by linarith only [h,hl],h.le⟩,47,hx 47,?_⟩
  have hm : moveX θ v i 47 ≤ r := (hx 47).2
  rw [abs_le]
  constructor <;> linarith only [h,hm,hu,hj 47,mul_lt_mul_of_pos_left extreme_nodes.2 hp]

theorem edge_ratios (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (he : edgeOf θ v i c) (y : ℝ) :
    sourcePdf c*gauss (y-raised θ v i c) ≤ 125*damp y*density θ v y ∧
    sourcePdf c*gauss (y-raised θ v i c) ≤ 200*damp y*rDensity (moveM θ v) (moveU θ v) y := by
  obtain ⟨hc,j,hx,hd⟩ := edge_node ht hv he
  have ha := (abs_le.mp (cut_bound ht hv i.castSucc)).1
  have hb := (abs_le.mp (cut_bound ht hv i.succ)).2
  have h₀ (t) (hh : t ∈ movedCell θ v i) : |raised θ v i t| ≤ 45 :=
    (displaced_geometry ht hv hh).2.1.le.trans (by norm_num)
  have hp := damp_pos y
  constructor
  · have hw := moved_width ht hv i
    unfold spanW at hw
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (density_le ht hv y i) (by positivity))
    exact continuous_ratio (real_continuous θ v i) ha hb (by linarith only [hw]) he h₀
      (fun _ hx => edge_closeness ht hv hc hx) y
  have hh := point_ratio (abs_le.mpr ⟨ha.trans hc.1,hc.2.trans hb⟩)
    (abs_le.mpr ⟨ha.trans hx.1,hx.2.trans hb⟩) hd (h₀ _ hc) (h₀ _ hx)
    (edge_closeness ht hv hc hx hd) y
  have hs := moved_strip ht hv
  have hi : rWeight (moveM θ v) (moveU θ v) y (i,j) ≤ rDensity (moveM θ v) (moveU θ v) y :=
    Finset.single_le_sum (f:=rWeight (moveM θ v) (moveU θ v) y)
      (fun p _ => (V13.FixedPath.weight_pos hs y p).le) (Finset.mem_univ (i,j))
  refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hi (by positivity)))
  rw [rWeight,move_identity]
  change _ ≤ 200*damp y * (ruleCoeff j*(spanW (displaced θ v) i/2)*sourcePdf (moveX θ v i j)*
    gauss (y-raised θ v i (moveX θ v i j)))
  have hpos := mul_pos hp (mul_pos (sourcePdf_pos (moveX θ v i j))
    (gauss_pos (y-raised θ v i (moveX θ v i j))))
  linarith only [mul_lt_mul_of_pos_right (move_lower ht hv i j) hpos,hpos]

theorem edge_mesh (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (he : edgeOf θ v i c) (hy : |y| ≤ 57) :
    sourcePdf c*gauss (y-raised θ v i c) ≤ 500*density θ v y ∧
    sourcePdf c*gauss (y-raised θ v i c) ≤ 500*rDensity (moveM θ v) (moveU θ v) y := by
  obtain ⟨h₁,h₂⟩ := edge_ratios ht hv he y
  have hp := (Real.exp_pos _).trans (continuous_floor ht hv hy)
  have hq := real_weight_pos (moved_strip ht hv) y
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (by linarith only [damp_mesh hy]) hp.le),
    h₂.trans (mul_le_mul_of_nonneg_right (by linarith only [damp_mesh hy]) hq.le)⟩

end Ellipse

end Wits.Gaussian.V14.Phase
