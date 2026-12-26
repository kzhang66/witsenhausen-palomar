/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP52OuterForce

@[expose] public section

/-! The full refit bound on the wide real disk. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath.WideSample
open Parameters V11 Flow V14.Inward.Reach.Joint
set_option maxRecDepth 24000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false

variable {θ x : ℝ} {i : Fin 13}
variable {y u b c : ℝ} {j : Fin 48} {z : ℂ}

theorem wide_width_positive (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    0 < phaseLength θ i := wide_width_pos ht i

theorem wide_phase_bound (ht : |θ-pinned| ≤ 0.004) : |phaseVar θ| ≤ 1 := by
  rw [phaseVar,abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.004)]
  exact (div_le_one (by norm_num : (0:ℝ)<0.004)).mpr ht

theorem wide_phase_point (ht : |θ-pinned| ≤ 0.004) (i : Fin 13)
    {z : ℝ} (hz : |z| ≤ 1) : pointW (phaseCut θ) i z ∈ phaseCell θ i := by
  have hp := wide_width_positive ht i
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  unfold phaseCell
  rw [mem_Icc,←sub_nonneg,←sub_nonneg (a:=phaseCut θ i.succ),
    (point_identity θ i z).1,(point_identity θ i z).2]
  exact ⟨mul_nonneg (by positivity) (by linarith),mul_nonneg (by positivity) (by linarith)⟩

theorem wide_from_cell (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (z : ℝ) :
    realSignal θ i (pointW (phaseCut θ) i z) = cellSeries θ i z := by
  have hp := wide_width_positive ht i
  rw [realSignal,localZ,(point_identity θ i z).1]
  congr 1
  field_simp; ring

theorem wide_grid_weight (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (j : Fin 48) :
    0.00658 < ruleCoeff j*(phaseLength θ i/2) := by
  have hn := (nodes_checked j).1
  have hw := (length_full ht i).1
  nlinarith only [hn,hw]

theorem wide_single_pos (ht : |θ-pinned| ≤ 0.004) (y : ℝ) (i : Fin 13) (j : Fin 48) :
    0 < singleDensity θ y i j :=
  mul_pos (mul_pos (lt_trans (by norm_num) (wide_grid_weight ht i j)) (sourcePdf_pos _))
    (mul_pos norm_pos (Real.exp_pos _))

theorem wide_on_original (ht : |θ-pinned| ≤ 0.004)
    (hx : x ∈ Icc (phaseCut θ i.castSucc) (phaseCut θ i.succ)) :
    |localZ θ i x| ≤ 1 := by
  have hp : 0 < phaseLength θ i := (by norm_num : (0:ℝ)<6.58).trans (length_full ht i).1
  rw [localZ,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hp,div_le_iff₀ hp]
  unfold phaseLength
  constructor <;> linarith [hx.1,hx.2]

theorem wide_phase_switch_motion (ht : |θ-pinned| ≤ 0.004) (j : Fin 14) :
    |phaseCut θ j-phaseCut pinned j| ≤ 1.34*0.004 := by
  let F := fun s : ℂ => phaseOp (indexCut j) (phaseT s)
  have hd (s : ℂ) : HasDerivAt F (phaseOp (indexCut j) (phaseD s)) s :=
    phaseOp_diff _ (ph_first s)
  have hh := disk_displacement (F:=F) (K:=1.34) (fun s => (hd s).differentiableAt)
    (fun s hs => by rw [(hd s).deriv];exact (switch_control hs j).1.le)
    (disk_real (show |θ-pinned| ≤ 0.004 from ht.trans (by norm_num)))
  unfold F at hh
  rw [indexCut,original_extension,original_extension,←Complex.ofReal_sub,←Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left ht (by norm_num))

theorem wide_cell_radius (ht : |θ-pinned| ≤ 0.004) (hx : x ∈ phaseCell θ i) : |x| < 50 := by
  have he (k) : |phaseCut θ k| < 50 := by
    have h := wide_phase_switch_motion ht k
    rw [switch_zero] at h
    linarith [(abs_sub_abs_le_abs_sub (phaseCut θ k) (cutRef k)).trans h,cut_radius k]
  exact abs_lt.mpr ⟨(abs_lt.mp (he _)).1.trans_le hx.1, hx.2.trans_lt (abs_lt.mp (he _)).2⟩

theorem wide_cell_signal (ht : |θ-pinned| ≤ 0.004) (hx : x ∈ phaseCell θ i) :
    |realSignal θ i x| ≤ 45 :=
  wide_series_range ht i (wide_on_original ht hx)

theorem wide_grid_amplitude (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (j : Fin 48) :
    |nodeSignal θ i j| < 45 := by
  have hx := (nodes_checked j).2.le
  have hh := (phase_changes (disk_real ht) hx i).2.2
  rw [profile_extension,profile_extension,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
  have hg := (original_geometry phase_origin (FixedPath.phase_point phase_origin i hx)).2.1.1
  rw [FixedPath.from_cell phase_origin] at hg
  rw [nodeSignal,nodePoint,wide_from_cell ht]
  linarith only [hg,(abs_sub_abs_le_abs_sub _ _).trans hh,disk_real ht]

theorem wide_retain_one (ht : |θ-pinned| ≤ 0.004) (y : ℝ) (i : Fin 13) (j : Fin 48) :
    singleDensity θ y i j ≤ gridDensity θ y := by
  have hs := wide_single_pos ht y
  exact le_trans (Finset.single_le_sum (f:=singleDensity θ y i) (fun k _ => (hs i k).le)
    (Finset.mem_univ j))
    (Finset.single_le_sum (f:=fun l => ∑ k, singleDensity θ y l k)
      (fun l _ => Finset.sum_nonneg fun k _ => (hs l k).le)
      (Finset.mem_univ i))

theorem wide_grid_pos (ht : |θ-pinned| ≤ 0.004) (y : ℝ) : 0 < gridDensity θ y :=
  (wide_single_pos ht y 0 0).trans_le (wide_retain_one ht y 0 0)

theorem wide_grid_fit_range (ht : |θ-pinned| ≤ 0.004) (y : ℝ) :
    |gridFit θ y| ≤ 45 := by
  rw [gridFit,abs_div,abs_of_pos (wide_grid_pos ht y),div_le_iff₀ (wide_grid_pos ht y)]
  rw [gridDensity,Finset.mul_sum]
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun i => ∑ j, singleDensity θ y i j*nodeSignal θ i j)) ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun j => singleDensity θ y i j*nodeSignal θ i j)) ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul,abs_of_pos (wide_single_pos ht y i j),mul_comm]
  exact mul_le_mul_of_nonneg_right (wide_grid_amplitude ht i j).le (wide_single_pos ht y i j).le

theorem wide_extension_slope (ht : |θ-pinned| ≤ 0.004)
    (hx : x ∈ phaseCell θ i) :
    |deriv (realSignal θ i) x| < 0.060 := by
  let z := localZ θ i x
  have hh : |z| ≤ 1.001 := (wide_on_original ht hx).trans (by norm_num)
  have hl := (length_full ht i).1
  have hl' : 0 < phaseLength θ i := by linarith
  have ha : |slopeZ θ i z| ≤ (oscillation i:ℝ)/arcScale*1.2 := by
    rw [slopeZ,Fin.sum_univ_succ,oscillation,Nat.cast_sum,Finset.sum_div,Finset.sum_mul]
    simp only [Fin.val_zero,Nat.cast_zero,zero_mul,mul_zero,zero_add]
    refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun k : Fin 10 =>
      arcSeries (coeffRow i k.succ) (phaseVar θ)*((k.succ.val:ℝ)*auxT k.succ.val z))) ?_
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Nat.cast_mul,Nat.cast_pow]
    exact estimate_mode _ k.succ (by norm_num) (fun j hj => extended_range hh j (by omega))
      (wide_phase_bound ht)
  have he : (oscillation i:ℝ)*100 ≤ 15*arcScale := by exact_mod_cast (row_file i).2.1
  have hw : (oscillation i:ℝ)/arcScale ≤ 0.15 :=
    (div_le_iff₀ arith_scale).mpr (by linarith)
  rw [(physical_slope θ i x).deriv,abs_mul,abs_div,abs_of_pos hl',abs_of_pos (by norm_num : (0:ℝ)<2),
    ←mul_div_assoc,div_lt_iff₀ hl']
  unfold z at ha
  linarith

theorem wide_near_node (ht : |θ-pinned| ≤ 0.004) (i : Fin 13)
    (he : x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) :
    x ∈ phaseCell θ i ∧ ∃ j, |x-nodePoint θ i j| ≤ 0.00904 := by
  have hw := (length_full ht i).2
  have hp := wide_width_positive ht i
  have hh : phaseCut θ i.castSucc < phaseCut θ i.succ := sub_pos.mp hp
  have hm (j) := wide_phase_point ht i (nodes_checked j).2.le
  rcases he with rfl | rfl
  · refine ⟨⟨le_rfl,hh.le⟩,0,?_⟩
    rw [nodePoint,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hm 0).1),(point_identity _ _ _).1]
    have hn := extreme_nodes.1
    rw [sub_neg_eq_add] at hn
    have hb := mul_le_mul_of_nonneg_left hn.le hp.le
    linarith
  · refine ⟨⟨hh.le,le_rfl⟩,47,?_⟩
    rw [nodePoint,abs_of_nonneg (sub_nonneg.mpr (hm 47).2),(point_identity _ _ _).2]
    have hb := mul_le_mul_of_nonneg_left extreme_nodes.2.le hp.le
    linarith

theorem wide_same_cell_lip (ht : |θ-pinned| ≤ 0.004)
    (hx : x ∈ phaseCell θ i) (hc : c ∈ phaseCell θ i) :
    |realSignal θ i x-realSignal θ i c| ≤ 0.060*|x-c| := by
  have hh (a) (ha : a ∈ phaseCell θ i) : ‖deriv (realSignal θ i) a‖ ≤ 0.060 := by
    rw [Real.norm_eq_abs]
    exact (wide_extension_slope ht ha).le
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun a _ => (physical_slope θ i a).differentiableAt) hh (convex_Icc _ _) hc hx

theorem wide_cut_to_grid (ht : |θ-pinned| ≤ 0.004) (i : Fin 13)
    (he : x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) :
    ∃ j, |x-nodePoint θ i j| ≤ 0.00904 ∧
      |realSignal θ i x-nodeSignal θ i j| < 0.0006 ∧
      0.00658 < ruleCoeff j*(phaseLength θ i/2) := by
  obtain ⟨hx,j,hj⟩ := wide_near_node ht i he
  refine ⟨j,hj,?_,wide_grid_weight ht i j⟩
  unfold nodeSignal
  have hu : nodePoint θ i j ∈ phaseCell θ i := wide_phase_point ht i (nodes_checked j).2.le
  exact (wide_same_cell_lip ht hx hu).trans_lt (by linarith)

theorem wide_boundary_ratio (ht : |θ-pinned| ≤ 0.004) (i : Fin 13)
    (he : x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) (hy : |y| ≤ 60) :
    sourcePdf x * gauss (y-realSignal θ i x) ≤ 200*gridDensity θ y := by
  obtain ⟨hx,_⟩ := wide_near_node ht i he
  obtain ⟨k,hk,hs,hm⟩ := wide_cut_to_grid ht i he
  have hn : nodePoint θ i k ∈ phaseCell θ i := wide_phase_point ht i (nodes_checked k).2.le
  have hu : |realSignal θ i x| ≤ 45 :=
    wide_cell_signal ht hx
  let a := nodeSignal θ i k
  let u := realSignal θ i x
  let c := nodePoint θ i k
  let d := (c^2-x^2)/50+((y-a)^2-(y-u)^2)/2
  have hd : d ≤ 0.1 :=
    factor_exponents (wide_cell_radius ht hx).le (wide_cell_radius ht hn).le hk hu
      (wide_grid_amplitude ht i k).le hs.le hy rfl
  have hr : Real.exp d ≤ 200*(ruleCoeff k*(phaseLength θ i/2)) :=
    ((Real.exp_le_exp.mpr hd).trans (Real.exp_bound_div_one_sub_of_interval
      (by norm_num) (by norm_num))).trans (by linarith)
  have hrel : sourcePdf x*gauss (y-u) =
      Real.exp d*(sourcePdf c*gauss (y-a)) := by
    unfold gauss sourcePdf sourceShape
    rw [show d = -(x^2/50)-((y-u)^2/2)- (-(c^2/50)-((y-a)^2/2)) by unfold d;ring,
      Real.exp_sub]
    simp only [sub_eq_add_neg,Real.exp_add]
    field_simp
  have hp := mul_nonneg (sourcePdf_pos c).le (show 0 ≤ gauss (y-a) from
    (mul_pos norm_pos (Real.exp_pos _)).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (wide_retain_one ht y i k) (by norm_num : (0:ℝ)≤200))
  change sourcePdf x*gauss (y-u) ≤ 200*(ruleCoeff k*(phaseLength θ i/2)*sourcePdf c*gauss (y-a))
  rw [hrel]
  exact (mul_le_mul_of_nonneg_right hr hp).trans_eq (by ring)

end Wits.Gaussian.V13.FixedPath.WideSample
