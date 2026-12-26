/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterThree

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


variable {A Q L R S : ℝ} {m n N : ℕ}

def lateCap (R S d : ℝ) (m : ℕ) :=
  R*capTail (obs m) + S*capTail (obs m-d)

def feeCap (R S d v : ℝ) (m n : ℕ) :=
  0.75*capTail (v-obs m) + 0.25*capTail (v-obs n) +
  0.25*lateCap R S d m + 0.75*lateCap R S d n

theorem sum_late_fee (hr : 0 ≤ R) (hs : 0 ≤ S) (hd : 1 ≤ obs m-d) (N : ℕ) :
    ∑ i ∈ Finset.range N, 0.01*lateFee R S d m i ≤ lateCap R S d m := by
  have he := late_sum (show 1 ≤ obs m-0 by linarith only [obs_lo m]) N
  rw [sub_zero] at he
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left he hr)
    (mul_le_mul_of_nonneg_left (late_sum hd N) hs))
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by unfold lateFee; exact le_of_eq (by ring)

theorem sum_three_fee (hr : 0 ≤ R) (hs : 0 ≤ S) (hd : 1 ≤ obs m-d)
    (hm : m ≤ n) (hn : n ≤ N) (hv : 1 ≤ v-obs n) :
    ∑ i ∈ Finset.range N, 0.01*threeFee R S d v m n i ≤ feeCap R S d v m n := by
  have hv' : 1 ≤ v-obs m := by linarith only [obs_mono hm,hv]
  have hd' : 1 ≤ obs n-d := by linarith only [obs_mono hm,hd]
  apply le_trans _ (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (early_sum (hm.trans hn) hv') (by norm_num : (0:ℝ) ≤ 0.75))
    (mul_le_mul_of_nonneg_left (early_sum hn hv) (by norm_num : (0:ℝ) ≤ 0.25)))
    (mul_le_mul_of_nonneg_left (sum_late_fee hr hs hd N) (by norm_num : (0:ℝ) ≤ 0.25)))
    (mul_le_mul_of_nonneg_left (sum_late_fee hr hs hd' N) (by norm_num : (0:ℝ) ≤ 0.75)))
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by unfold threeFee; exact le_of_eq (by ring)

def tableCap (p : Parameters) (A Q L v : ℝ) (m n : ℕ) :=
  (v+0.46)^2*feeCap (firstMass p A Q L) (secondMass p A Q) (0.20*Q) v m n +
    debit (v-1.5) + debit (18-v)

theorem sum_table (p : Parameters) (hQ : Q ∈ Icc (0:ℝ) 5.75) (hl : 0 ≤ L)
    (hd : 1 ≤ obs m-0.20*Q) (hm : m ≤ n) (hn : n ≤ 1650) (hv : 1 ≤ v-obs n) :
    obsTable 0.46 v (envelope p A Q L) (coverB v) ≤ tableCap p A Q L v m n := by
  have hr : 0 ≤ firstMass p A Q L :=
    (div_pos (mul_pos (by norm_num) (tpos p _)) (tpos p _)).le
  have hs : 0 ≤ secondMass p A Q := (div_pos (tpos p _) (tpos p _)).le
  unfold obsTable tableCap
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_three_fee hr hs hd hm hn hv)
    (sq_nonneg (v+0.46)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hh := envelope_pos p A (obs i) hQ hl
  have hg : 0 ≤ v := by linarith only [hv,obs_lo n]
  rw [mul_left_comm ((v+0.46)^2)]
  exact mul_le_mul_of_nonneg_left ((obs_reduced hh hg).trans
    (mul_le_mul_of_nonneg_left (threshold hh (two_masses p A L hQ (obs_lo i)) hm hv)
      (sq_nonneg _))) (by norm_num)


end Wits.Gaussian.V14.Geo.OuterTrial
