/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeSeriesDerivative

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open ClassicalBounds ClassicalBounds.Strips Central
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
variable {θ x y u v : ℝ}
theorem arc_speed (hθ : |θ-pinned| ≤ 9.685e-10) (a : List ℤ) :
    |arcSeries a (phaseVar θ)-arcSeries a 0| ≤
    (moment2 a:ℝ)*250*9.685e-10/arcScale := by
  have hv : |phaseVar θ| ≤ 250*9.685e-10 := by
    rw [phaseVar,abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.004),div_le_iff₀ (by norm_num : (0:ℝ)<0.004)]
    linarith
  exact (slope_estimate a (hv.trans (by norm_num))).trans
    (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)).trans_eq
      (mul_assoc _ _ _).symm) arith_scale.le)

theorem cut_speed (hθ : |θ-pinned| ≤ 9.685e-10) (k : Fin 14) :
    |phaseCut θ k-phaseCut pinned k| ≤ 1.322*9.685e-10 := by
  have hh : (moment2 (arcColumns (initial k)):ℝ)*250*1000 ≤ 1322*arcScale := by
    exact_mod_cast full_velocities k
  rw [phaseCut,phaseCut,show phaseVar pinned = 0 by simp [phaseVar]]
  exact (arc_speed hθ _).trans (by rw [div_le_iff₀ arith_scale];linarith only [hh])


theorem phase_width (hθ : |θ-pinned| ≤ 9.685e-10) (i : Fin 13) : 6.57 ≤ phaseLength θ i := by
  have hi : (minWidth i:ℝ)*arcScale ≤ ((cutZ i.succ:ℝ)-cutZ i.castSucc)*100 := by
    exact_mod_cast (integer_weights i).2.2
  have hh : (minWidth i:ℝ)/100 ≤ phaseLength pinned i := by
    rw [phaseLength,switch_zero,switch_zero,cutRef,cutRef,←sub_div,le_div_iff₀ arith_scale]
    linarith only [hi]
  have hp : 6.58 ≤ phaseLength pinned i := by
    unfold minWidth at hh;split_ifs at hh <;> push_cast at hh <;> linarith only [hh]
  unfold phaseLength at hp ⊢
  linarith only [hp,(abs_le.mp (cut_speed hθ i.succ)).1,(abs_le.mp (cut_speed hθ i.castSucc)).2]

theorem local_eq (hθ : |θ-pinned| ≤ 9.685e-10) (i : Fin 13) (x : ℝ) :
    phaseLength θ i * localZ θ i x = 2*x-phaseCut θ i.castSucc-phaseCut θ i.succ := by
  have h : 0 < phaseLength θ i := lt_of_lt_of_le (by norm_num : (0:ℝ) < 6.57) (phase_width hθ i)
  rw [localZ,mul_sub,mul_div_cancel₀ _ h.ne',mul_one,phaseLength]
  ring

theorem local_motion (hθ : |θ-pinned| ≤ 9.685e-10) (i : Fin 13)
    (hx : |localZ θ i x| ≤ 1.00061) :
    |localZ θ i x-localZ pinned i x| ≤ (if outside i then (0.294:ℝ) else 0.403)*9.685e-10 := by
  let z := localZ θ i x
  have h : (localZ θ i x-localZ pinned i x)*phaseLength pinned i =
      (phaseCut pinned i.castSucc-phaseCut θ i.castSucc)*(1-z)+
      (phaseCut pinned i.succ-phaseCut θ i.succ)*(1+z) := by
    have h₁ := local_eq hθ i x
    have h₂ := local_eq (θ:=pinned) (by norm_num) i x
    unfold phaseLength at h₁ h₂ ⊢
    unfold z
    linear_combination h₁-h₂
  have ha : |localZ θ i x-localZ pinned i x| * phaseLength pinned i ≤
      1.322*9.685e-10*2.002 := by
    have hp : 0 < phaseLength pinned i := lt_of_lt_of_le (by norm_num : (0:ℝ) < 6.57) (phase_width (θ:=pinned) (by norm_num) i)
    rw [←abs_of_pos hp,←abs_mul,h]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_sub_comm (phaseCut pinned _),abs_sub_comm (phaseCut pinned _)]
    apply (add_le_add (mul_le_mul_of_nonneg_right (cut_speed hθ i.castSucc) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (cut_speed hθ i.succ) (abs_nonneg _))).trans
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hz : |z| ≤ 1.00061 := hx
    obtain ⟨hl,hu⟩ := abs_le.mp hz
    rcases le_total 0 (1-z) with h₀|h₀ <;> rcases le_total 0 (1+z) with h₁|h₁ <;>
      (first | rw [abs_of_nonneg h₀] | rw [abs_of_nonpos h₀]) <;>
      (first | rw [abs_of_nonneg h₁] | rw [abs_of_nonpos h₁]) <;> linarith only [hl,hu,h₀,h₁]
  have hi : (minWidth i:ℝ)*arcScale ≤ ((cutZ i.succ:ℝ)-cutZ i.castSucc)*100 := by
    exact_mod_cast (integer_weights i).2.2
  have hh : (minWidth i:ℝ)/100 ≤ phaseLength pinned i := by
    rw [phaseLength,switch_zero,switch_zero,cutRef,cutRef,←sub_div,le_div_iff₀ arith_scale]
    linarith only [hi]
  have hh' := mul_le_mul_of_nonneg_left hh (abs_nonneg (localZ θ i x-localZ pinned i x))
  unfold minWidth at hh'
  split_ifs at hh' ⊢ <;> push_cast at hh' <;> linarith only [ha,hh']

theorem scaled_product {n m : ℕ}
    (hu : |u| ≤ (n:ℝ)*250*9.685e-10/arcScale) (hv : |v| ≤ (m:ℝ)/25) :
    |u| * |v| ≤ ((↑(n*250*m):ℝ)*9.685e-10)/(25*arcScale) := by
  refine (mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)).trans_eq ?_
  push_cast
  have := arith_scale
  field_simp

theorem moving_coefficients (hθ : |θ-pinned| ≤ 9.685e-10)
    (i : Fin 13) (hx : |x| ≤ 1.001) :
    |cellSeries θ i x - cellSeries pinned i x| ≤
      (phaseLimit i:ℝ)/1000*9.685e-10 := by
  have h : (shiftWeight i:ℝ)*1000 ≤ (phaseLimit i:ℝ)*25*arcScale := by
    exact_mod_cast (integer_weights i).1
  rw [cellSeries,cellSeries,show phaseVar pinned = 0 by simp [phaseVar],← Finset.sum_sub_distrib]
  refine le_trans ?_ (b := (shiftWeight i:ℝ)*9.685e-10/(25*arcScale)) ?_
  · rw [shiftWeight,Nat.cast_sum,Finset.sum_mul,Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [←sub_mul,abs_mul]
    exact scaled_product (arc_speed hθ (coeffRow i k)) (weighted hx k)
  · rw [div_le_iff₀ (by have := arith_scale;positivity)]
    linarith only [h]

theorem moving_argument (i : Fin 13) (hx : |x| ≤ 1.001) (hy : |y| ≤ 1.001) :
    |cellSeries pinned i x - cellSeries pinned i y| ≤ 0.147*|x-y| := by
  have h : (positionWeight i:ℝ)*1000 ≤ 147*25*arcScale := by
    exact_mod_cast (integer_weights i).2.1
  rw [cellSeries,cellSeries,show phaseVar pinned = 0 by simp [phaseVar],← Finset.sum_sub_distrib]
  refine le_trans ?_ (b := (positionWeight i:ℝ)*|x-y|/(25*arcScale)) ?_
  · rw [positionWeight,Nat.cast_sum,Finset.sum_mul,Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [←mul_sub,abs_mul,series_zero,abs_div,abs_of_pos arith_scale]
    apply (mul_le_mul_of_nonneg_left (weighted_difference hx hy k) (by positivity)).trans_eq
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_natAbs,Int.cast_abs]
    have := arith_scale
    field_simp
  · rw [div_le_iff₀ (by have := arith_scale;positivity)]
    linarith only [mul_le_mul_of_nonneg_right h (abs_nonneg (x-y))]

theorem drift (hθ : |θ-pinned| ≤ 9.685e-10) (i : Fin 13)
    (hx : |localZ θ i x| ≤ 1.00061) :
    |realSignal θ i x-realSignal pinned i x| ≤
    (if outside i then 1.42 else 1.34)*9.685e-10 := by
  have hm := local_motion hθ i hx
  have hs : |localZ θ i x| ≤ 1.001 := hx.trans (by norm_num)
  have ht : |localZ pinned i x| ≤ 1.001 := by
    have he := abs_sub_abs_le_abs_sub (localZ pinned i x) (localZ θ i x)
    rw [abs_sub_comm (localZ pinned i x)] at he
    split_ifs at hm <;> linarith only [hx,he,hm]
  rw [realSignal,realSignal]
  apply (abs_sub_le _ (cellSeries pinned i (localZ θ i x)) _).trans
  apply (add_le_add (moving_coefficients hθ i hs) (moving_argument i hs ht)).trans
  unfold phaseLimit
  split_ifs at hm ⊢ <;> push_cast <;> linarith only [hm]



end Wits.Gaussian.V14.Inward.Arc
