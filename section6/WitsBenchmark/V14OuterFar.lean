/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterOrient
public import WitsBenchmark.V13EndPathSwap

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13 V13.FixedPath
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem sufficient_log {W q : ℝ → ℝ} {l : ℝ} (hl : 5.39 ≤ l)
    (hp : ∀ x, 0 < W x)
    (hd : ∀ x, HasDerivAt (fun t => Real.log (W t)) (l-x-q x) x)
    (hm : Monotone q) (h₁ : q 1.4 ≤ 0.84) (h₂ : q 1.65 ≤ 3.10) :
    LogSlopes W := by
  refine ⟨hp,fun x => (hd x).differentiableAt,?_,?_,?_⟩
  · intro x hx
    rw [(hd x).deriv]
    linarith [hm (show x ≤ 1.4 by linarith)]
  · intro x hx
    rw [(hd x).deriv]
    linarith [hm hx.2,hx.2]
  · intro x hx
    rw [(hd x).deriv]
    linarith [hm hx.2,hx.2]

def endpoint (b : ℝ → ℝ) (u : ℝ) : Prop :=
  (∀ y, |y-u| ≤ 1.4 → |b y-u| ≤ 0.84) ∧
  (∀ y, |y-u| ≤ 1.65 → |b y-u| ≤ 3.10)

theorem left_log (h : Data μ U V M) (a u v : ℝ) (hl : 5.39 ≤ v-u)
    (he : endpoint (V13.FixedPath.post μ U V a) u) :
    LogSlopes (fun x => w μ U V a u v (u+x)) := by
  refine sufficient_log (q:=fun x => V13.FixedPath.post μ U V a (u+x)-u) hl
    (fun x => w_pos h _ _ _ _) ?_ ?_ ?_ ?_
  · intro x
    refine HasDerivAt.congr_deriv ((log_weight h a u v (u+x)).comp x ((hasDerivAt_id' x).const_add u)) (Eq.symm ?_)
    unfold r;ring
  · exact fun x y hxy => sub_le_sub_right (post_monotone h a (add_le_add le_rfl hxy)) u
  · exact (abs_le.mp (he.1 _ (by rw [add_sub_cancel_left,abs_of_pos (by norm_num)]))).2
  · exact (abs_le.mp (he.2 _ (by rw [add_sub_cancel_left,abs_of_pos (by norm_num)]))).2

theorem right_log (h : Data μ U V M) (a u v : ℝ) (hl : 5.39 ≤ v-u)
    (he : endpoint (V13.FixedPath.post μ U V a) v) :
    LogSlopes (fun x => w μ U V a u v (v-x)) := by
  refine sufficient_log (q:=fun x => v-V13.FixedPath.post μ U V a (v-x)) hl
    (fun x => w_pos h _ _ _ _) ?_ ?_ ?_ ?_
  · intro x
    refine HasDerivAt.congr_deriv ((log_weight h a u v (v-x)).comp x ((hasDerivAt_id' x).const_sub v)) (Eq.symm ?_)
    unfold r;ring
  · exact fun x y hxy => sub_le_sub_left (post_monotone h a (sub_le_sub_left hxy v)) v
  · exact (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (he.1 _
      (by rw [sub_sub_cancel_left,abs_neg,abs_of_pos (by norm_num)])))
  · exact (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (he.2 _
      (by rw [sub_sub_cancel_left,abs_neg,abs_of_pos (by norm_num)])))

theorem P_integrable (h : Data μ U V M) (a u v : ℝ) :
    Integrable (fun y => w μ U V a u v y*Wits.Variation.P (y-u) (y-v)) := by
  have hU := Growth.id.sub (Growth.con u)
  have hV := Growth.id.sub (Growth.con v)
  exact w_integrable h a u v ((((hU.sq.mul hV.sq).add (hU.mul hV)).sub hU.sq).sub hV.sq)

theorem far_pair (h : Data μ U V M) (a u v : ℝ) (hl : 5.39 ≤ v-u)
    (hu : endpoint (V13.FixedPath.post μ U V a) u) (hv : endpoint (V13.FixedPath.post μ U V a) v) :
    0 ≤ ∫ y, w μ U V a u v y*Wits.Variation.P (y-u) (y-v) := by
  let W := fun t => w μ U V a u v (u+t)
  let F := fun y => w μ U V a u v y*Wits.Variation.P (y-u) (y-v)
  have he : halfCost W (v-u) = fun x => F (u+x)/(v-u)^2 := by
    funext x
    unfold halfCost F W
    rw [add_sub_cancel_left,show u+x-v = x-(v-u) by ring]
    ring
  have hi : Integrable (halfCost W (v-u)) := by
    rw [he]
    have h₀ := (integrable_comp_sub_left F u).mpr (P_integrable h a u v)
    have h₁ := (integrable_comp_sub_left (fun x => F (u-x)) 0).mpr h₀
    simp only [zero_sub,sub_neg_eq_add] at h₁
    exact h₁.div_const _
  have hh : (fun x => W (v-u-x)) = fun x => w μ U V a u v (v-x) := by
    funext x
    unfold W
    rw [show u+(v-u-x) = v-x by ring]
  have hq := both_halves (left_log h a u v hl hu)
    (by rw [hh];exact right_log h a u v hl hv) hl hi
  rw [he,integral_div,integral_add_left_eq_self F u] at hq
  rw [le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < v-u)),zero_mul] at hq
  exact hq

end Wits.Gaussian.V14.Outer
