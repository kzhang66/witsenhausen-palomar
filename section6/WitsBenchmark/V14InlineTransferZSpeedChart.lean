/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferZSpeedSum
public import WitsBenchmark.V14OuterE22Geometry

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Outer Local13 Debit Rows.Thirteen
namespace Speed

def chart (l r x : ℝ) := 2*(x-l)/(r-l)-1
def z (i : Fin 13) (θ x : ℝ) := chart (refcut θ i.castSucc) (refcut θ i.succ) x
variable {l₀ r₀ l r x θ : ℝ}

theorem multiplier {t : ℝ} (ht : |t| ≤ 1.001) : |t-1|+|t+1| ≤ 2.002 := by
  have h := abs_le.mp ht
  rcases le_total t 1 with h₁|h₁ <;> rcases le_total (-1) t with h₂|h₂
  · rw [abs_of_nonpos (by linarith : t-1 ≤ 0),abs_of_nonneg (by linarith : 0 ≤ t+1)]
    linarith
  · rw [abs_of_nonpos (by linarith : t-1 ≤ 0),abs_of_nonpos (by linarith : t+1 ≤ 0)]
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ t-1),abs_of_nonneg (by linarith : 0 ≤ t+1)]
    linarith
  linarith

theorem change {e : ℝ} (hp : l < r) (hq : l₀ < r₀) (he : 0 ≤ e)
    (hl : |l-l₀| ≤ 1.34*e) (hr : |r-r₀| ≤ 1.34*e)
    (hu : |chart l₀ r₀ x| ≤ 1.001) :
    |chart l r x-chart l₀ r₀ x| * (r-l) ≤ 2.002*1.34*e := by
  have heq : (chart l r x-chart l₀ r₀ x)*(r-l) =
      (chart l₀ r₀ x-1)*(l-l₀)-(chart l₀ r₀ x+1)*(r-r₀) := by
    unfold chart
    field_simp [(sub_pos.mpr hp).ne',(sub_pos.mpr hq).ne']
    ring
  have he' := congrArg abs heq
  rw [abs_mul,abs_of_pos (sub_pos.mpr hp)] at he'
  rw [he']
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hl (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hr (abs_nonneg _))).trans ?_
  rw [←add_mul,mul_assoc (2.002:ℝ)]
  exact mul_le_mul_of_nonneg_right (multiplier hu) (by positivity)

theorem chart_bound (hp : 6.58 < r-l) (hl : l-0.0022 ≤ x) (hr : x ≤ r+0.0022) :
    |chart l r x| ≤ 1.001 := by
  have hh := within_cell (by linarith : l < r) hl hr
  rw [chart,show 2*(x-l)/(r-l)-1 = (2*x-r-l)/(r-l) by
    field_simp [show r-l ≠ 0 by linarith];ring]
  apply hh.trans
  rw [add_comm,←le_sub_iff_add_le,div_le_iff₀ (by linarith : 0 < r-l)]
  linarith only [hp]

theorem chart_speed (i : Fin 13) (hθ : |θ-phase| ≤ 3.45e-8)
    (hz : |z i phase x| ≤ 1.001) :
    |z i θ x-z i phase x| ≤ (speed i:ℝ)/1000*|θ-phase| := by
  have h := hθ.trans (by norm_num : (3.45e-8:ℝ) ≤ 0.00026)
  have h₀ := small_argument (h.trans (by norm_num))
  have hh : 6.58 < refcut θ i.succ-refcut θ i.castSucc := nominal_width h₀ i
  have hj : 6.58 < refcut phase i.succ-refcut phase i.castSucc :=
    nominal_width (small_argument (by norm_num)) i
  have hp : 0 < refcut θ i.succ-refcut θ i.castSucc := by linarith only [hh]
  have hc := change (sub_pos.mp hp) (by linarith only [hj] :
    refcut phase i.castSucc < refcut phase i.succ) (abs_nonneg _)
    (Align.movement h i.castSucc i).1 (Align.movement h i.succ i).1 hz
  apply (mul_le_mul_iff_of_pos_right hp).mp
  refine hc.trans ?_
  rw [mul_right_comm _ |θ-phase|]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  by_cases hend : isEnd i
  · simp only [speed,hend,if_true]
    norm_num
    simp only [isEnd,Bool.or_eq_true,decide_eq_true_eq] at hend
    rcases hend with he|he
    · subst i
      change _ ≤ _*(location 1 (argument θ)-location 0 (argument θ))
      rw [(actual_ends _).1]
      linarith only [(last_cuts h₀).1.1]
    subst i
    change _ ≤ _*(location 13 (argument θ)-location 12 (argument θ))
    rw [(actual_ends _).2]
    linarith only [(last_cuts h₀).2.2]
  simp only [speed,hend,if_false]
  norm_num
  linarith only [hh]

theorem physical_speed (i : Fin 13) (hθ : |θ-phase| ≤ 3.45e-8)
    (hl : refcut phase i.castSucc-0.0021 ≤ x) (hr : x ≤ refcut phase i.succ+0.0021) :
    |localPoly cells (argument θ) (refcut θ) i x -
      localPoly cells (argument phase) (refcut phase) i x| ≤ 1.42*|θ-phase| := by
  have h := hθ.trans (by norm_num : (3.45e-8:ℝ) ≤ 0.00026)
  have h₀ := small_argument (h.trans (by norm_num))
  have h₁ : |argument phase| ≤ 0.75 := small_argument (by norm_num)
  have hz : |z i phase x| ≤ 1.001 := chart_bound (show 6.58 <
    refcut phase i.succ-refcut phase i.castSucc from nominal_width h₁ i)
    (by linarith only [hl]) (by linarith only [hr])
  have hw : |z i θ x| ≤ 1.001 := by
    have hw₁ : |refcut θ i.castSucc-refcut phase i.castSucc| ≤ 1.34*|θ-phase| :=
      (Align.movement h i.castSucc i).1
    have hw₂ : |refcut θ i.succ-refcut phase i.succ| ≤ 1.34*|θ-phase| :=
      (Align.movement h i.succ i).1
    refine chart_bound (show 6.58 < refcut θ i.succ-refcut θ i.castSucc from nominal_width h₀ i)
      ?_ ?_
    · linarith only [hl,(abs_le.mp hw₁).2,hθ]
    linarith only [hr,(abs_le.mp hw₂).1,hθ]
  refine trial_difference i (h₀.trans (by norm_num [phase_norm]))
    (h₁.trans (by norm_num [phase_norm])) (hw.trans_eq spot_norm.symm) (hz.trans_eq spot_norm.symm)
    (abs_nonneg _) ?_ (chart_speed i hθ hz)
  change |(θ-phase)/0.004-(phase-phase)/0.004| ≤ _
  rw [sub_self,zero_div,sub_zero,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.004)]
  exact le_of_eq (by ring)
end Speed
end Wits.Gaussian.V14.InlineTransfer
