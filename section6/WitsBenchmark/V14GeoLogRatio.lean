/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14AdjacentTrace_M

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

theorem hazard_ceiling (hp : p.σ=5) (r : ℝ) : deriv (hazard p) r ≤ 1/25 := by
  have hi : 0 ≤ (∫ x, (x-r-(25*hazard p r-r))^2 ∂ProbabilityTheory.cond p.source (Ioi r)) :=
    integral_nonneg (fun _ => sq_nonneg _)
  rw [trial_effort hp,add_sub_cancel] at hi
  have hj (w : ℝ) : 25*dens p r*(r-2*w)/tail p r = 25*hazard p r*(r-2*w) := by
    unfold hazard
    ring
  rw [hj] at hi
  rw [(hazard_diff hp r).deriv]
  linarith only [hi]

def logRatio (p : Parameters) (s r : ℝ) := Real.log (dens p (r+s)/tail p r)

theorem ratio_d (hp : p.σ=5) (s x : ℝ) :
    HasDerivAt (logRatio p s) (hazard p x-(x+s)/25) x := by
  have hd (z : ℝ) : 0 < dens p z := gaussianPDFReal_pos _ _ _ p.Vpos
  rw [show logRatio p s = (fun z => Real.log (dens p (z+s))-Real.log (tail p z)) from
    funext fun z => Real.log_div (hd _).ne' (tpos p z).ne']
  have he : HasDerivAt (fun z => dens p (z+s)) (-(x+s)/25*dens p (x+s)) x := by
    simpa only [mul_one,Function.comp_def] using
      (dens_diff hp (x+s)).comp x ((hasDerivAt_id' x).add_const s)
  convert (he.log (hd _).ne').sub (log_diff hp x) using 1
  rw [mul_div_cancel_right₀ _ (hd _).ne']
  ring

theorem ratio_dd (hp : p.σ=5) (s x : ℝ) :
    HasDerivAt (deriv (logRatio p s)) (deriv (hazard p) x-1/25) x := by
  rw [show deriv (logRatio p s) = fun t => hazard p t-(t+s)/25 from
    funext fun t => (ratio_d hp s t).deriv]
  exact (hazard_diff hp x).differentiableAt.hasDerivAt.sub
    (((hasDerivAt_id' x).add_const s).div_const 25)

theorem ratio_concave (hp : p.σ=5) (s : ℝ) :
    ConcaveOn ℝ univ (logRatio p s) := by
  apply concaveOn_of_deriv2_nonpos' convex_univ
    (fun x _ => (ratio_d hp s x).differentiableAt.differentiableWithinAt)
    (fun x _ => (ratio_dd hp s x).differentiableAt.differentiableWithinAt)
  intro x _
  change deriv (deriv (logRatio p s)) x ≤ 0
  rw [(ratio_dd hp s x).deriv]
  exact sub_nonpos.mpr (hazard_ceiling hp x)

theorem mills_convex (hp : p.σ=5) :
    ConvexOn ℝ univ (fun r => Real.log (tail p r/dens p r)) := by
  have he : (fun r => Real.log (tail p r/dens p r)) = -(logRatio p 0) := by
    funext r
    simp only [Pi.neg_apply,logRatio,add_zero,← Real.log_inv,inv_div]
  rw [he]
  exact (ratio_concave hp 0).neg

theorem density_endpoint (hp : p.σ=5) (s : ℝ) (hr : r ∈ Icc a b) :
    min (dens p (a+s)/tail p a) (dens p (b+s)/tail p b) ≤ dens p (r+s)/tail p r := by
  have hb : a ≤ b := hr.1.trans hr.2
  rcases hb.eq_or_lt with he | hu
  · rw [le_antisymm hr.2 (he ▸ hr.1)]
    exact min_le_right _ _
  have hv := sub_pos.mpr hu
  have ht := div_nonneg (sub_nonneg.mpr hr.2) hv.le
  have hw := div_nonneg (sub_nonneg.mpr hr.1) hv.le
  have hw' : (b-r)/(b-a)+(r-a)/(b-a) = 1 := by
    rw [← add_div,show b-r+(r-a) = b-a by ring,div_self hv.ne']
  have hj := (ratio_concave hp s).2 (mem_univ a) (mem_univ b) ht hw hw'
  simp only [smul_eq_mul] at hj
  rw [show (b-r)/(b-a)*a+(r-a)/(b-a)*b = r by field_simp;ring] at hj
  have hd (x : ℝ) : 0 < dens p (x+s)/tail p x :=
    div_pos (gaussianPDFReal_pos _ _ _ p.Vpos) (tpos p x)
  rcases le_total (logRatio p s a) (logRatio p s b) with h|h
  · apply le_trans (min_le_left _ _)
    apply (Real.log_le_log_iff (hd a) (hd r)).mp
    change logRatio p s a ≤ logRatio p s r
    linarith only [hj,mul_le_mul_of_nonneg_left h hw,congrArg (fun z => z*logRatio p s a) hw']
  apply le_trans (min_le_right _ _)
  apply (Real.log_le_log_iff (hd b) (hd r)).mp
  change logRatio p s b ≤ logRatio p s r
  linarith only [hj,mul_le_mul_of_nonneg_left h ht,congrArg (fun z => z*logRatio p s b) hw']

end Wits.Gaussian.V14.Geo
