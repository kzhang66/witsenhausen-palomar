/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathZBounds

@[expose] public section

/-! ### V13EndPathZAnchors -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


def anchored (j : Fin 14) (a b : ℤ) :=
  atIndex (arcColumns (initial j)) 0 = a ∧ atIndex (arcColumns (initial j)) 1 = b ∧
  ∀ k : Fin 19, atIndex (arcColumns (initial j)) (k.val+2) = 0

theorem anchor_rows :
    anchored 0 (-39520000000000000000000) 0 ∧
    anchored 7 2635699698814625328000 3200000000000000000 ∧
    anchored 13 39520000000000000000000 0 := by
  unfold anchored
  decide +kernel

theorem affine_cut {j : Fin 14} {a b : ℤ} (ha : anchored j a b) (θ : ℝ) :
    phaseCut θ j = ((a:ℝ) + b*phaseVar θ)/arcScale := by
  rw [phaseCut,arcSeries,Finset.sum_range_succ',Finset.sum_range_succ']
  rw [Finset.sum_eq_zero (fun k hk => show
    (atIndex (arcColumns (initial j)) (k+1+1):ℝ)*cheb (k+1+1) (phaseVar θ) = 0 by
      rw [ha.2.2 ⟨k,Finset.mem_range.mp hk⟩,Int.cast_zero,zero_mul])]
  rw [ha.1,ha.2.1,cheb,cheb,mul_one,zero_add,add_comm]

theorem anchored_switches (θ : ℝ) :
    phaseCut θ 0 = -49.4 ∧ phaseCut θ 13 = 49.4 ∧ phaseCut θ 7 = θ := by
  rw [affine_cut anchor_rows.1,affine_cut anchor_rows.2.2,affine_cut anchor_rows.2.1]
  norm_num [arcScale,phaseVar,pinned]
  ring

theorem cut_radius (j : Fin 14) : |cutRef j| ≤ 49.4 := by
  have hn : ∀ k : Fin 14, |cutZ k| * 10 ≤ 494*(arcScale:ℤ) := by decide +kernel
  have hh : |(cutZ j:ℝ)| *10 ≤ 494*(arcScale:ℝ) := by exact_mod_cast hn j
  rw [cutRef,abs_div,abs_of_pos arith_scale,div_le_iff₀ arith_scale]
  linarith

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathZDeviation -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


theorem higher_residual (θ : ℝ) (i : Fin 13) (z : ℝ) :
    cellSeries θ i z-phaseCenter θ i-coeff1 θ i*z =
    ∑ k : Fin 9, arcSeries (coeffRow i k.succ.succ) (phaseVar θ)*cheb k.succ.succ.val z := by
  rw [residual,Fin.sum_univ_succ,show (0:Fin 10).succ = 1 by rfl,
    show cheb (1:Fin 11).val z = z by rfl,coeff1,add_sub_cancel_left]

theorem residual_estimate (ht : |θ-pinned| ≤ 0.000000035) {z : ℝ} (hz : |z| ≤ 1) (i : Fin 13) :
    |cellSeries θ i z-phaseCenter θ i-coeff1 θ i*z| ≤ 0.003 := by
  have he : 1000*(restZ i:ℝ) ≤ 3*arcScale := by exact_mod_cast (linear_check i).2.2.2.2
  refine le_trans ?_ (show (restZ i:ℝ)/arcScale ≤ 0.003 by
    rw [div_le_iff₀ arith_scale];linarith)
  rw [higher_residual,restZ,Nat.cast_sum,Finset.sum_div]
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun k : Fin 9 =>
    arcSeries (coeffRow i k.succ.succ) (phaseVar θ)*cheb k.succ.succ.val z)) ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (cheb_bounded _ hz)).trans
    (real_coeff _ ((normalized_phase ht).trans (by norm_num)))

def shift0 (θ : ℝ) (i : Fin 13) :=
  phaseCenter θ i-(phaseCut θ i.succ+phaseCut θ i.castSucc)/2
def shift1 (θ : ℝ) (i : Fin 13) := coeff1 θ i-phaseLength θ i/2

theorem departure_center (i : Fin 13) :
    |shift0 pinned i| + |shift1 pinned i| ≤ 4.54 := by
  have he : (|2*(central (coeffRow i 0):ℝ)-((cutZ i.succ:ℝ)+cutZ i.castSucc)|+
      |2*(linearZ i:ℝ)-((cutZ i.succ:ℝ)-cutZ i.castSucc)|)*1000 ≤ 9080*(arcScale:ℝ) := by
    exact_mod_cast displacement_check i
  have hp := arith_scale
  have hs : phaseVar pinned = 0 := by simp [phaseVar]
  have h0 : shift0 pinned i =
      (2*(central (coeffRow i 0):ℝ)-((cutZ i.succ:ℝ)+cutZ i.castSucc))/(2*arcScale) := by
    rw [shift0,phaseCenter,hs,series_zero,switch_zero,switch_zero,cutRef,cutRef]
    field_simp
    skip
  have h1 : shift1 pinned i =
      (2*(linearZ i:ℝ)-((cutZ i.succ:ℝ)-cutZ i.castSucc))/(2*arcScale) := by
    rw [shift1,coeff1,hs,series_zero,phaseLength,switch_zero,switch_zero,cutRef,cutRef,linearZ]
    field_simp
  rw [h0,h1,abs_div,abs_div,←add_div,abs_of_pos (by positivity : (0:ℝ)<2*arcScale),
    div_le_iff₀ (by positivity)]
  linarith

end Wits.Gaussian.V13.FixedPath
end
end
