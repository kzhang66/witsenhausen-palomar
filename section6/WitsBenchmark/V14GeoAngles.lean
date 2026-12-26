/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoArithmetic_M
public import WitsBenchmark.PracOverlap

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

def sineMax (l u : ℝ) :=
  if u ≤ 0.97 then sin (freq*u) else if 0.98 ≤ l then sin (freq*l) else 1

theorem distance_angles (hl : 0 ≤ l) (hu : u ≤ 1.94) (he : e ∈ Icc l u) :
    cos (freq*e) ∈ Icc (cos (freq*u)) (cos (freq*l)) ∧
    sin (freq*e) ∈ Icc (min (sin (freq*l)) (sin (freq*u))) (sineMax l u) := by
  have h1 := mul_nonneg freq_pos.le hl
  have h2 := mul_le_mul_of_nonneg_left he.1 freq_pos.le
  have h3 := mul_le_mul_of_nonneg_left he.2 freq_pos.le
  have h4 : freq*u ≤ π := by
    linarith only [mul_le_mul_of_nonneg_left hu freq_pos.le,freq_limits.2,Real.pi_gt_d20]
  have hs {x y : ℝ} (ha : 0 ≤ x) (hb : x ≤ y) (hc : y ≤ π/2) : sin x ≤ sin y :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ha,Real.pi_pos]) hc hb
  have ht {x y : ℝ} (ha : π/2 ≤ x) (hb : x ≤ y) (hc : y ≤ π) : sin y ≤ sin x := by
    rw [← Real.sin_pi_sub y,← Real.sin_pi_sub x]
    exact hs (by linarith) (by linarith) (by linarith)
  refine ⟨⟨Real.cos_le_cos_of_nonneg_of_le_pi (h1.trans h2) h4 h3,
    Real.cos_le_cos_of_nonneg_of_le_pi h1 (h3.trans h4) h2⟩,?_,?_⟩
  · rcases le_total (freq*e) (π/2) with h|h
    · exact (min_le_left ..).trans (hs h1 h2 h)
    exact (min_le_right ..).trans (ht h h3 h4)
  rw [sineMax]
  split
  · rename_i h
    exact hs (h1.trans h2) h3 (by linarith only [mul_le_mul_of_nonneg_left h freq_pos.le,freq_limits.2,Real.pi_gt_d20])
  split
  · rename_i h
    exact ht (by linarith only [mul_le_mul_of_nonneg_left h freq_pos.le,
      freq_limits.1,Real.pi_lt_d20]) h2 (h3.trans h4)
  exact Real.sin_le_one _

def rectangleMin (a b l u : ℝ) := min (min (a*l) (b*l)) (min (a*u) (b*u))

theorem prod_min (hx : x ∈ Icc a b) (hy : y ∈ Icc l u) : rectangleMin a b l u ≤ x*y := by
  have he (t : ℝ) : min (a*t) (b*t) ≤ x*t := by
    rcases le_total 0 t with h|h
    · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_right hx.1 h)
    exact (min_le_right ..).trans (mul_le_mul_of_nonpos_right hx.2 h)
  rcases le_total 0 x with h|h
  · exact (min_le_left ..).trans ((he l).trans (mul_le_mul_of_nonneg_left hy.1 h))
  exact (min_le_right ..).trans ((he u).trans (mul_le_mul_of_nonpos_left hy.2 h))

def trigMin (L U A B l u : ℝ) :=
  0.35 + rectangleMin (A-0.35) (B-0.35) (cos (freq*u)) (cos (freq*l)) +
    0.08*rectangleMin (-U) (-L) (min (sin (freq*l)) (sin (freq*u))) (sineMax l u)/freq

theorem trig_min {L U A V D : ℝ} (hl : 0 ≤ l) (hu : u ≤ 1.94)
    (he : e ∈ Icc l u) (hD : D ∈ Icc L U) (hV : V ∈ Icc A B) :
    trigMin L U A B l u ≤ 0.35+(V-0.35)*cos (freq*e)-0.08*D*sin (freq*e)/freq := by
  obtain ⟨hc,hs⟩ := distance_angles hl hu he
  have h1 := prod_min (show V-0.35 ∈ Icc (A-0.35) (B-0.35) from
    ⟨sub_le_sub_right hV.1 _,sub_le_sub_right hV.2 _⟩) hc
  have h2 := prod_min (show -D ∈ Icc (-U) (-L) from ⟨neg_le_neg hD.2,neg_le_neg hD.1⟩) hs
  unfold trigMin
  refine le_trans (add_le_add (add_le_add (le_refl _) h1)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤0.08))
      freq_pos.le)) (le_of_eq ?_)
  ring

end Wits.Gaussian.V14.Geo
