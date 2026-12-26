/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingODE

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

def angle (D e : ℝ) := min 0.971 (max (e-0.096*D) 0)
def second (V D e : ℝ) :=
  0.35-(0.35-V+0.00384*D^2)*cos (freq*angle D e)

theorem distance (hw : 0 ≤ w) (hw' : w ≤ 0.096*D) (hd : D ≤ 5.85)
    (he : 0 ≤ e) (he' : e ≤ 1.94) :
    angle D e ≤ |e-w| ∧ |e-w| ≤ 1.94 := by
  refine ⟨(min_le_right (0.971:ℝ) _).trans (max_le ?_ (abs_nonneg _)),?_⟩
  · exact le_trans (by linarith only [hw'] : _ ≤ e-w) (le_abs_self _)
  exact abs_le.mpr ⟨by linarith only [hw',hd,he],by linarith only [hw,he']⟩

theorem angle_limits (D e : ℝ) : 0 ≤ angle D e ∧ angle D e < reach :=
  ⟨le_min (by norm_num) (le_max_right _ _), (min_le_left _ _).trans_lt reach_bounds.1⟩

theorem second_price (hf : Forced f) (hb : Center f (u+w))
    (hw : 0 ≤ w) (hw' : w ≤ 0.096*D) (hd : D ≤ 5.85)
    (he : 0 ≤ e) (he' : e ≤ 1.94)
    (hu : V-0.00384*D^2 ≤ f (u+w)) :
    second V D e ≤ f (u+e) := by
  have hh := distance hw hw' hd he he'
  have ha := angle_limits D e
  have hc := cosine_distance hf hb.2 (show |u+e-(u+w)| ≤ 1.94 by
    rw [add_sub_add_left_eq_sub];exact hh.2)
  rw [add_sub_add_left_eq_sub] at hc
  have h₁ := cos_monotone ha.1 hh.2 hh.1
  have h₂ := reach_cos ha.1 ha.2.le
  unfold second
  linarith only [hc,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hb.1.le),
    mul_le_mul_of_nonneg_right hu h₂]

theorem second_V (hv : V ≤ v) :
    second v D e - v ≤ second V D e - V := by
  unfold second
  linarith only [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr (Real.cos_le_one (freq*angle D e)))]

theorem second_grid (hV : V ≤ v) (hv : v ≤ 0.35)
    (hd : 0 ≤ D) (hd' : D ≤ d) (he : a ≤ e) :
    second v d a - v ≤ second V D e - V := by
  refine (le_trans ?_ (second_V (D:=D) (e:=e) hV))
  have hh : angle d a ≤ angle D e := min_le_min le_rfl (max_le_max (by linarith) le_rfl)
  have ha := angle_limits d a
  have hc := cos_monotone ha.1 (by linarith only [(angle_limits D e).2,reach_bounds.2]) hh
  have hr := reach_cos ha.1 ha.2.le
  unfold second
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hd' 2) hr,
    mul_le_mul_of_nonneg_left hc (show 0 ≤ 0.35-v+0.00384*D^2 by
      linarith only [hv,sq_nonneg D])]

end Wits.Gaussian.V14.Saving
