/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoCrossOrder_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

def rightPiece (c s : ℝ) := max (s-c) 0 ^2
def leftPiece (c s : ℝ) := max (c-s) 0 ^2

theorem rightUp (c : ℝ) : Monotone (rightPiece c) :=
  fun _ _ h => pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_right h _) le_rfl) _

theorem leftDown (c : ℝ) : Antitone (leftPiece c) :=
  fun _ _ h => pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_left h _) le_rfl) _

theorem halves (c s : ℝ) : (s-c)^2 = rightPiece c s+leftPiece c s := by
  unfold rightPiece leftPiece
  rcases le_total s c with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring
  rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
  ring

theorem whole_integrable (p : Parameters) (a c : ℝ) :
    Integrable (fun x => (x-a-c)^2) p.source := by
  have hi : MemLp (fun x : ℝ => x) 2 p.source :=
    (memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mpr p.source_moment.1
  exact ((hi.sub (memLp_const a)).sub (memLp_const c)).integrable_sq

theorem right_integrable (p : Parameters) (a c : ℝ) :
    Integrable (fun x => rightPiece c (x-a)) p.source := by
  apply (whole_integrable p a c).mono'
  · exact (show Continuous _ by unfold rightPiece; fun_prop).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,halves,abs_of_nonneg (show 0 ≤ rightPiece c (x-a) from sq_nonneg _)]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem left_integrable (p : Parameters) (a c : ℝ) :
    Integrable (fun x => leftPiece c (x-a)) p.source := by
  apply (whole_integrable p a c).mono'
  · exact (show Continuous _ by unfold leftPiece; fun_prop).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,halves,abs_of_nonneg (show 0 ≤ leftPiece c (x-a) from sq_nonneg _)]
  exact le_add_of_nonneg_left (sq_nonneg _)

def rightEffort (p : Parameters) (r c : ℝ) :=
  let w := r+c
  ((25+w^2)*tail p w-25*w*dens p w)/tail p r

def leftEffort (p : Parameters) (r c : ℝ) :=
  let w := r+c
  25+w^2+25*dens p r*(r-2*w)/tail p r - rightEffort p r c

theorem both_halves (p : Parameters) (r c : ℝ) :
    (∫ x, (x-r-c)^2 ∂ProbabilityTheory.cond p.source (Ioi r)) =
      (∫ x, rightPiece c (x-r) ∂ProbabilityTheory.cond p.source (Ioi r)) +
      (∫ x, leftPiece c (x-r) ∂ProbabilityTheory.cond p.source (Ioi r)) := by
  simp_rw [halves c,conditional_formula]
  rw [integral_add (right_integrable p r c).integrableOn (left_integrable p r c).integrableOn,add_div]

theorem trial_left (hp : p.σ=5) (r : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (∫ x, leftPiece c (x-r) ∂ProbabilityTheory.cond p.source (Ioi r)) = leftEffort p r c := by
  rw [← add_sub_cancel_left
      (∫ x, rightPiece c (x-r) ∂ProbabilityTheory.cond p.source (Ioi r))
      (∫ x, leftPiece c (x-r) ∂ProbabilityTheory.cond p.source (Ioi r)),
    ← both_halves,trial_effort hp]
  unfold rightPiece
  rw [trial_right hp r hc]
  rfl

theorem left_order (hp : p.σ=5) (hab : a ≤ b) (c : ℝ) :
    (∫ x, leftPiece c (x-a) ∂ProbabilityTheory.cond p.source (Ioi a)) ≤
      (∫ x, leftPiece c (x-b) ∂ProbabilityTheory.cond p.source (Ioi b)) := by
  have hm : Monotone (fun s => -leftPiece c s) :=
    fun _ _ h => neg_le_neg (leftDown c h)
  have hh := cond_increase hp hab hm (left_integrable p a c).neg (left_integrable p b c).neg
  rwa [integral_neg,integral_neg,neg_le_neg_iff] at hh

theorem cond_le {F G : ℝ → ℝ} (hi : Integrable F p.source) (hj : Integrable G p.source)
    (hle : ∀ x, F x ≤ G x) :
    (∫ x, F x ∂ProbabilityTheory.cond p.source (Ioi r)) ≤
      ∫ x, G x ∂ProbabilityTheory.cond p.source (Ioi r) := by
  rw [conditional_formula,conditional_formula]
  exact div_le_div_of_nonneg_right (integral_mono hi.integrableOn hj.integrableOn hle) (tpos p _).le

theorem trial_upper (hp : p.σ=5) (hr : r ∈ Icc a b) (hq : q ∈ Icc l u) (hv : u ≤ v) :
    (∫ x, ((r-q)+v-x)^2 ∂ProbabilityTheory.cond p.source (Ioi r)) ≤
    rightEffort p a (v-u)+leftEffort p b (v-l) := by
  have he (x : ℝ) : ((r-q)+v-x)^2 = (x-r-(v-q))^2 := by ring
  simp_rw [he]
  rw [both_halves]
  apply add_le_add
  · apply le_trans (cond_le (r:=r) (right_integrable p r (v-q))
      (right_integrable p r (v-u)) (fun x => pow_le_pow_left₀ (le_max_right _ _)
        (max_le_max (by linarith only [hq.2]) le_rfl) _))
    exact le_trans (cond_increase hp hr.1 (rightUp _) (right_integrable p _ _)
      (right_integrable p _ _)) (trial_right hp a (sub_nonneg.mpr hv)).le
  apply le_trans (cond_le (r:=r) (left_integrable p r (v-q))
    (left_integrable p r (v-l)) (fun x => pow_le_pow_left₀ (le_max_right _ _)
      (max_le_max (by linarith only [hq.1]) le_rfl) _))
  exact le_trans (left_order hp hr.2 _) (trial_left hp b (by linarith only [hq.1,hq.2,hv])).le

end Wits.Gaussian.V14.Geo
