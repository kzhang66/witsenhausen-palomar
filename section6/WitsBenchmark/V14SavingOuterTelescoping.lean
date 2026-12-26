/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterCut
public import WitsBenchmark.V14GeoConvex_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


variable {c : ℝ} {i j n m : ℕ}

def capTail (c : ℝ) := (0.01+1/c)*bell c

theorem positive_bell (x : ℝ) : 0 < bell x := phi_pos 0 x

theorem telescope (hc : 1 ≤ c) (hx : c ≤ x) :
    0.01*bell x ≤ (0.01+1/c)*(bell x-bell (x+0.01)) := by
  have hp : 0 < c := by linarith
  have hh := bell_tangent (x:=x+0.01) (by linarith) (hc.trans hx)
  rw [(bell_diff _).deriv] at hh
  have ht := mul_le_mul_of_nonneg_right (show c ≤ x+0.01 by linarith) (positive_bell (x+0.01)).le
  apply le_of_mul_le_mul_left _ hp
  rw [←mul_assoc c (0.01+1/c), mul_add, mul_one_div_cancel hp.ne']
  linarith only [hh,ht]

theorem obs_mono : Monotone obs := by
  intro i j hij
  unfold obs
  gcongr

def early (v : ℝ) (m i : ℕ) := if i<m then bell (v-obs (i+1)) else 0
def late (d : ℝ) (m i : ℕ) := if i<m then 0 else bell (obs i-d)

theorem early_sum (hm : m ≤ n) (hv : 1 ≤ v-obs m) :
    ∑ i ∈ Finset.range n, 0.01*early v m i ≤ capTail (v-obs m) := by
  let w := 0.01+1/(v-obs m)
  have hw : 0 < w := by
    have hp : 0 < v-obs m := by linarith
    unfold w; positivity
  let F (i : ℕ) := w*bell (v-obs (min i m))
  have he : ∑ i ∈ Finset.range n, 0.01*early v m i ≤ F n - F 0 := by
    rw [←Finset.sum_range_sub F n]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold early F
    split
    next hi =>
      rw [min_eq_left hi,min_eq_left hi.le,←mul_sub]
      have ht := telescope hv (sub_le_sub_left (obs_mono hi) v)
      rw [next_obs,show v-(obs i+0.01)+0.01=v-obs i by ring] at ht
      rwa [next_obs]
    next hi =>
      rw [min_eq_right (show m ≤ i+1 by omega),min_eq_right (not_lt.mp hi)]
      simp
  refine he.trans ((sub_le_self _ (mul_nonneg hw.le (positive_bell _).le)).trans ?_)
  unfold F
  rw [min_eq_right hm]
  exact le_rfl

theorem late_sum (hd : 1 ≤ obs m-d) (n : ℕ) :
    ∑ i ∈ Finset.range n, 0.01*late d m i ≤ capTail (obs m-d) := by
  let w := 0.01+1/(obs m-d)
  have hw : 0 < w := by
    have hp : 0 < obs m-d := by linarith
    unfold w; positivity
  let F (i : ℕ) := -(w*bell (obs (max i m)-d))
  have he : ∑ i ∈ Finset.range n, 0.01*late d m i ≤ F n - F 0 := by
    rw [←Finset.sum_range_sub F n]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold late F
    split
    next hi =>
      rw [max_eq_right hi,max_eq_right hi.le]
      simp
    next hi =>
      rw [max_eq_left (show m ≤ i+1 by omega),max_eq_left (not_lt.mp hi),neg_sub_neg,←mul_sub]
      have ht := telescope hd (sub_le_sub_right (obs_mono (not_lt.mp hi)) d)
      rwa [next_obs,show obs i+0.01-d=obs i-d+0.01 by ring]
  refine he.trans ?_
  unfold F
  rw [max_eq_right (Nat.zero_le m),neg_sub_neg]
  exact sub_le_self _ (mul_nonneg hw.le (positive_bell _).le)


end Wits.Gaussian.V14.Geo.OuterTrial
