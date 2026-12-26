/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoConvex_M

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
variable {A Q β : ℝ}
def lag (i : ℕ) : ℝ := i/10
def stepWeight (p : Parameters) (A Q : ℝ) (i : ℕ) :=
  weight p A Q (-lag (i+1)) (-lag i)
def stepShift (i : ℕ) := gamma (lag (i+1))
def M₀ (p : Parameters) (A Q : ℝ) := (tail p (A-2.5) - tail p (A+Q)) / tail p (A+Q)
def meanShift (p : Parameters) (A Q : ℝ) :=
    (∑ i ∈ Finset.range 25, stepShift i *
      (tail p (A-lag (i+1))-tail p (A-lag i))) / (M₀ p A Q * tail p (A+Q))

theorem lag_range {i : ℕ} (hi : i ∈ Finset.range 25) :
    0 ≤ lag i ∧ lag i ≤ lag (i+1) ∧ lag (i+1) ≤ 2.5 := by
  have hi' : i ≤ (24:ℕ) := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have ht : (i:ℝ) ≤ 24 := by exact_mod_cast hi'
  unfold lag
  push_cast
  exact ⟨by positivity,by linarith,by linarith⟩

theorem M₀_pos (p : Parameters) (A : ℝ) (hq : 0 ≤ Q) : 0 < M₀ p A Q := by
  have he := span p (show A-2.5 ≤ A+Q by linarith)
  unfold M₀
  rw [← he]
  apply div_pos _ (tpos p _)
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  have hh := gaussianReal_absolutelyContinuous' 0 p.Vpos h
  simp at hh
  linarith

theorem total_weight (p : Parameters) (A Q : ℝ) :
    (∑ i ∈ Finset.range 25, stepWeight p A Q i) + weight p A Q 0 Q = M₀ p A Q := by
  unfold stepWeight weight M₀
  simp only [← sub_eq_add_neg]
  rw [← Finset.sum_div,Finset.sum_range_sub (fun j => tail p (A-lag j))]
  rw [show lag 25 = 2.5 by norm_num [lag],show lag 0=0 by norm_num [lag],sub_zero,add_zero]
  ring

theorem weighted_shift (p : Parameters) (A : ℝ) (hq : 0 ≤ Q) :
    (∑ i ∈ Finset.range 25, stepWeight p A Q i * stepShift i) =
      M₀ p A Q * meanShift p A Q := by
  have hw := M₀_pos p A hq
  have he (x : ℝ) : M₀ p A Q * (x/(M₀ p A Q * tail p (A+Q))) = x / tail p (A+Q) := by
    rw [← mul_div_assoc,mul_div_mul_left _ _ hw.ne']
  rw [meanShift,he]
  simp only [stepWeight,weight,← sub_eq_add_neg]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem step_nonneg (p : Parameters) (A Q : ℝ) {i : ℕ} (hi : i ∈ Finset.range 25) :
    0 ≤ stepWeight p A Q i ∧ 0 ≤ stepShift i := by
  obtain ⟨hl,hm,hu⟩ := lag_range hi
  exact ⟨weight_nn p A Q (neg_le_neg hm),
    (gamma_spec (show lag (i+1) ∈ Icc 0 4.2 from ⟨hl.trans hm,by linarith⟩)).1.1⟩

theorem shift_nn (p : Parameters) (A : ℝ) (hq : 0 ≤ Q) : 0 ≤ meanShift p A Q := by
  apply nonneg_of_mul_nonneg_right _ (M₀_pos p A hq)
  rw [← weighted_shift p A hq]
  exact Finset.sum_nonneg (fun i hi => mul_nonneg (step_nonneg p A Q hi).1 (step_nonneg p A Q hi).2)

theorem shifted_jensen (p : Parameters) (A : ℝ) (hq : 0 ≤ Q) (hy : 1 ≤ y) :
    M₀ p A Q * bell (y+meanShift p A Q) ≤
    (∑ i ∈ Finset.range 25, stepWeight p A Q i * bell (y+stepShift i)) +
    weight p A Q 0 Q * bell y := by
  let b := meanShift p A Q
  let m := stepWeight p A Q
  let P := weight p A Q 0 Q
  let D := deriv bell (y+b)
  have hb := shift_nn p A hq
  have hx : 1 ≤ y+b := by unfold b; linarith
  have h1 : (∑ i ∈ Finset.range 25, (m i*(bell (y+b)-D*b)+m i*stepShift i*D))
      ≤ ∑ i ∈ Finset.range 25, m i*bell (y+stepShift i) := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hm,hg⟩ := step_nonneg p A Q hi
    have hh := bell_tangent hx (show 1 ≤ y+stepShift i by linarith)
    unfold m D
    linarith only [mul_le_mul_of_nonneg_left hh hm]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul] at h1
  have hw : (∑ i ∈ Finset.range 25, m i) = M₀ p A Q - P :=
    eq_sub_of_add_eq (total_weight p A Q)
  have he : (∑ i ∈ Finset.range 25, m i*stepShift i) = M₀ p A Q*b := weighted_shift p A hq
  rw [hw,he] at h1
  have h2 := mul_le_mul_of_nonneg_left (bell_tangent hx hy) (weight_nn p A Q hq)
  unfold P D m b at h1
  unfold b at h2
  linarith only [h1,h2]

end Wits.Gaussian.V14.Geo
