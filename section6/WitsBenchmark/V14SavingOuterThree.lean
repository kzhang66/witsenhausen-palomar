/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterEnvelopeTwo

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


variable {A B D P R S : ℝ} {i j n m : ℕ}

theorem between_harm (hp : 0 < P) (hb : 0 < B) :
    harm P B ≤ (P+B)/4 := by
  rw [harm,div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg (P-B)]

theorem early_exact (hi : i<m) (hv : 1 ≤ v-obs m) :
    early v m i = coverB v (obs i) := by
  have hh := obs_mono (show i+1 ≤ m from hi)
  rw [next_obs] at hh
  rw [early,if_pos hi,next_obs,coverB,max_eq_right (show obs i-v ≤ v-(obs i+0.01) by linarith),max_eq_right (by linarith)]

def lateFee (R S d : ℝ) (m i : ℕ) :=
  R*late 0 m i + S*late d m i

def threeFee (R S d v : ℝ) (m n i : ℕ) :=
  0.75*early v m i + 0.25*early v n i +
  0.25*lateFee R S d m i + 0.75*lateFee R S d n i

theorem late_ge (hi : m ≤ i)
    (hp : P ≤ R*bell (obs i)+S*bell (obs i-d)) : P ≤ lateFee R S d m i := by
  unfold lateFee late
  rw [if_neg (not_lt.mpr hi),if_neg (not_lt.mpr hi),sub_zero]
  exact hp

theorem threshold (hp : 0 < P)
    (hh : P ≤ R*bell (obs i)+S*bell (obs i-d))
    (hmn : m ≤ n) (hv : 1 ≤ v-obs n) :
    harm P (coverB v (obs i)) ≤ threeFee R S d v m n i := by
  have hb : 0 < coverB v (obs i) := positive_bell _
  have hz : 1 ≤ v-obs m := by linarith only [hv,obs_mono hmn]
  have ht (k : ℕ) (h : i<k) : lateFee R S d k i = 0 := by simp [lateFee,late,h]
  have he (k : ℕ) (h : k ≤ i) : early v k i = 0 := if_neg (not_lt.mpr h)
  unfold threeFee
  by_cases hm : i < m
  · have hn := hm.trans_le hmn
    rw [early_exact hm hz,early_exact hn hv,ht _ hm,ht _ hn]
    linarith only [(sum_harm hp hb.le).2]
  by_cases hn : i < n
  · rw [he _ (not_lt.mp hm),early_exact hn hv,ht _ hn]
    linarith only [between_harm hp hb,late_ge (not_lt.mp hm) hh]
  rw [he _ (not_lt.mp hm),he _ (not_lt.mp hn)]
  have hh' := (sum_harm hb hp.le).2
  rw [show harm (coverB v (obs i)) P = harm P (coverB v (obs i)) by unfold harm;ring] at hh'
  linarith only [hh',late_ge (not_lt.mp hm) hh,late_ge (not_lt.mp hn) hh]

theorem obs_reduced (hp : 0 < P) (hv : 0 ≤ v) :
    obsCap 0.46 v P (coverB v y) y ≤ (v+0.46)^2*harm P (coverB v y) := by
  have hb : 0 < coverB v y := positive_bell _
  unfold obsCap
  split
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv (by linarith) 2)
      (sum_harm hp hb.le).1
  exact le_rfl


end Wits.Gaussian.V14.Geo.OuterTrial
