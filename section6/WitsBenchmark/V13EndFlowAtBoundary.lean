/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowRateCont
public import WitsBenchmark.V13EndFlowJump

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

theorem joint_g (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K q v : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => gRow C f K p.1 p.2 q) (t,v) := by
  simp_rw [shift_D h]
  exact continuousAt_const.sub (motion_both hf hp hs hc v q).1

theorem along_b (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u)
    (K : ℝ) (i : Fin (n+1)) {X : ℝ → ℝ} (hx : Continuous X) :
    ContinuousAt (fun a => bRow C f K a (X a) ((C i).u (X a)) (C i).q) t := by
  simp_rw [shift_E h]
  have := (C i).hu
  refine ContinuousAt.sub (by fun_prop) ?_
  exact ContinuousAt.comp (g:=fun p : ℝ × ℝ => ∫ z, valueII C f p.2 (C i).q p.1 z)
    (f:=fun a => (a,(C i).u (X a)))
    (motion_both hf hp hs hc ((C i).u (X t)) (C i).q).2 (by fun_prop)

theorem along_slope (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t)
    (K : ℝ) (i : Fin (n+1)) {X : ℝ → ℝ} (hx : Continuous X) :
    ContinuousAt (fun a => rowSlope K (postAt C f a) (X a) (val (C i) a (X a))) t := by
  have hv : Continuous (fun a => val (C i) a (X a)) :=
    ((C i).hu.comp hx).add (continuous_id.mul continuous_const)
  have he (a : ℝ) : rowSlope K (postAt C f a) (X a) (val (C i) a (X a)) =
      rowSlope K (postAt C f a) 0 (val (C i) a (X a)) - K*X a := by
    unfold rowSlope;ring
  simp_rw [he]
  refine ContinuousAt.sub ?_ (continuousAt_const.mul hx.continuousAt)
  exact ContinuousAt.comp (g:=fun p : ℝ × ℝ => rowSlope K (postAt C f p.1) 0 p.2)
    (f:=fun a => (a,val (C i) a (X a))) (continuous_slope hf hp hs K 0 _)
    (continuousAt_id.prodMk hv.continuousAt)

theorem continuous_jump_rate (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K : ℝ) (k : Fin n) :
    ContinuousAt (fun a => bCut C f K a k) t := by
  let X := left (C k.succ)
  have hx : Continuous X := by unfold X left cut;fun_prop
  have hu (i : Fin (n+1)) : ContinuousAt (fun a => val (C i) a (X a)) t :=
    (((C i).hu.comp hx).add (continuous_id.mul continuous_const)).continuousAt
  have hd (i : Fin (n+1)) : ContinuousAt (fun a => deriv (C i).u (X a)) t :=
    (((hc i).continuous_deriv le_rfl).comp hx).continuousAt
  have hb (i : Fin (n+1)) := along_b h hf hp hs hc K i hx
  have hj (i : Fin (n+1)) := (along_slope hf hp hs K i hx).mul (hd i)
  exact ((((continuousAt_const.mul ((hu k.succ).sub (hu k.castSucc))).mul
    continuousAt_const).add (hb k.castSucc)).sub (hb k.succ)).add
      (continuousAt_const.mul ((hj k.castSucc).sub (hj k.succ)))

end Wits.Gaussian.V13.Flow
