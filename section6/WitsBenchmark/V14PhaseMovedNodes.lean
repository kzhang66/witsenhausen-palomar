/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathABVariation
public import WitsBenchmark.V13EndPathABChecked
public import WitsBenchmark.V13EndPathYRatios

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11
variable {θ z c u : ℝ} {v : Fin 14 → ℝ}

/-- V14, lines 7203–7205. Work in the extended cell so that both end
nodes, as well as the 48 quadrature nodes, are covered. -/
theorem displaced_point_lip (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (i : Fin 13) (hz : |z| ≤ 1) :
    |raised θ v i (pointW (displaced θ v) i z) - cellSeries θ i z| ≤
      0.065*0.002 + 1.1*0.002 := by
  let a := pointW (phaseCut θ) i z
  let b := pointW (displaced θ v) i z
  have hd : |b-a| ≤ 0.002 := by
    unfold b a
    rw [point_combo,point_combo,displaced,displaced]
    convert combo_abs hz (hv i.succ) (hv i.castSucc) using 2
    ring
  let T := Icc (phaseCut θ i.castSucc-0.002) (phaseCut θ i.succ+0.002)
  have ha : a ∈ phaseCell θ i := phase_point ht i hz
  have ha' : a ∈ T :=
    ⟨by linarith only [ha.1],by linarith only [ha.2]⟩
  have hb : b ∈ T :=
    ⟨by linarith only [ha.1,(abs_le.mp hd).1],by linarith only [ha.2,(abs_le.mp hd).2]⟩
  let w := fun k : Fin 14 => if k = i.castSucc then (-0.002:ℝ) else 0.002
  have hw (k) : |w k| ≤ 0.002 := by
    unfold w
    split <;> exact abs_le.mpr ⟨by norm_num,by norm_num⟩
  have hs (x) (hx : x ∈ T) : ‖deriv (realSignal θ i) x‖ ≤ 0.065 := by
    rw [Real.norm_eq_abs]
    refine (extension_slope ht hw ?_).le
    have hi : i.succ ≠ i.castSucc := by simp [Fin.ext_iff]
    simpa only [T,displaced,w,if_neg hi,if_true,sub_eq_add_neg] using hx
  have he : |realSignal θ i b-realSignal θ i a| ≤ 0.065*|b-a| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (physical_slope θ i x).differentiableAt) hs (convex_Icc _ _) ha' hb
  rw [←from_cell ht i z,raised,add_sub_right_comm]
  exact (abs_add_le _ _).trans ((add_le_add he (lift_size hv i)).trans
    (by linarith only [hd]))

theorem phase_node_box (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (i : Fin 13) (hz : |z| ≤ 1)
    (hc : |pointW cutRef i z-c| ≤ 1/10^8)
    (hu : |cellSeries pinned i z-u| ≤ 1/10^6) :
    |pointW (displaced θ v) i z-c| < 0.00200011 ∧
    |raised θ v i (pointW (displaced θ v) i z)-u| < 0.00234011 := by
  have hs := (phase_changes (disk_real (ht.trans (by norm_num))) hz i).2.2
  rw [profile_extension,profile_extension,←Complex.ofReal_sub,←Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at hs
  have hd (k) : |displaced θ v k-cutRef k| ≤ 0.002+1.34*0.000000035 := by
    have hh := phase_switch_motion ht k
    rw [switch_zero] at hh
    rw [displaced,add_sub_right_comm,add_comm (phaseCut θ k-cutRef k)]
    exact (abs_add_le _ _).trans (add_le_add (hv k) hh)
  constructor
  · refine (abs_sub_le _ (pointW cutRef i z) _).trans_lt ?_
    have hh : |pointW (displaced θ v) i z-pointW cutRef i z| ≤ 0.002+1.34*0.000000035 := by
      rw [point_combo,point_combo,add_sub_add_comm,←sub_mul,←sub_mul]
      exact combo_abs hz (hd i.succ) (hd i.castSucc)
    linarith only [hh,hc]
  refine (abs_sub_le _ (cellSeries θ i z) _).trans_lt ?_
  have hh := (abs_sub_le (cellSeries θ i z) (cellSeries pinned i z) u).trans
    (add_le_add hs hu)
  linarith only [displaced_point_lip ht hv i hz,hh,ht]

theorem moved_cut_box (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (k : Fin 11) :
    3/10^16 < lam k^2 ∧ (lam k)⁻¹ < 6*10^7 ∧
    |lam k^2-sourcePdf (cutRef (freeIndex k))| < sourcePdf (cutRef (freeIndex k))/10^13 ∧
    0.9958*lam k^2 ≤ sourcePdf (displaced θ v (freeIndex k)) ∧
    sourcePdf (displaced θ v (freeIndex k)) ≤ 1.0042*lam k^2 := by
  refine ⟨lam_floor k,?_,lam_checked k,lam_moved ht hv k⟩
  rw [←one_div,div_lt_iff₀ (lam_pos k)]
  by_contra! hh
  have hl : lam k ≤ 1/(6*10^7) := by linarith only [hh]
  have hsq := pow_le_pow_left₀ (lam_pos k).le hl 2
  linarith only [hsq,lam_floor k]

end Wits.Gaussian.V14.Phase
