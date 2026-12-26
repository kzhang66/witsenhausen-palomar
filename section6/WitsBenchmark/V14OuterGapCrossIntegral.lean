/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapCrossRaw_M
public import WitsBenchmark.V14OuterGapSum

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Cross

variable {a b v : ℝ} {R L A B j k n c : ℕ} {h : ℝ → ℝ}

theorem scaled_bell {z : ℝ} (hz : |z| ≤ tick (j+k)) :
    0.3989*val (ar ((j+k)^2)) ≤ gaussianPDFReal 0 1 z := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs,tick] at hh
  unfold gaussianPDFReal
  simp only [NNReal.coe_one,sub_zero,mul_one]
  refine mul_le_mul (by simpa only [one_div] using Wits.Cert.normalizer.le)
    ((ar_bound _).trans (Real.exp_le_exp.mpr ?_)) (val_nonneg _) (by positivity)
  rw [Nat.cast_pow]
  linarith only [hh]

theorem term_bound (hc : Continuous h)
    (he : ∀ z ∈ Icc (tick j) (tick (j+k)), 1 ≤ tick j*val (force R L A B j) →
      val (force R L A B j) ≤ v-h (v-z)) :
    val (term R L A B j k) ≤ ∫ z in -tick (j+k)..-tick j, integrand h v z := by
  have hw : -tick j - -tick (j+k) = (k:ℝ)/100 := by unfold tick;push_cast;ring
  have hn : -tick (j+k) ≤ -tick j := by
    linarith only [hw,Nat.cast_nonneg (α:=ℝ) k]
  have hi : Continuous (integrand h v) := by unfold integrand gaussianPDFReal;fun_prop
  unfold term
  dsimp only
  split
  next ht =>
    let t := force R L A B j
    let f := 3989*ar ((j+k)^2)*t*t / (1000000*unit^2)
    calc
      _ = ∫ _ in -tick (j+k)..-tick j, 100*val f := by
        change val (k*f) = _
        rw [intervalIntegral.integral_const,smul_eq_mul,hw,val,val,Nat.cast_mul]
        ring
      _ ≤ _ := by
        refine intervalIntegral.integral_mono_on hn intervalIntegrable_const
          (hi.intervalIntegrable _ _) ?_
        intro z hz
        have h₁ : -z ∈ Icc (tick j) (tick (j+k)) :=
          ⟨by linarith only [hz.2],by linarith only [hz.1]⟩
        have h₂ : 1 ≤ tick j*val t := by
          rw [tick,val,div_mul_div_comm,le_div_iff₀ (by have hu := unit_pos;positivity),one_mul]
          exact_mod_cast ht
        have h₃ := he _ h₁ h₂
        rw [sub_neg_eq_add] at h₃
        have h₄ : |z| ≤ tick (j+k) := by
          rw [abs_of_nonpos (by linarith only [h₁.1,tick_nonneg j])]
          exact h₁.2
        apply le_trans _ (mul_le_mul (scaled_bell h₄)
          (pow_le_pow_left₀ (val_nonneg _) h₃ 2) (sq_nonneg _) (gaussianPDFReal_nonneg ..))
        have hh := lower_div (3989*ar ((j+k)^2)*t*t) (1000000*unit^2)
        push_cast at hh
        exact scalar_bound unit_pos hh
  next _ =>
    rw [val,Nat.cast_zero,zero_div]
    exact intervalIntegral.integral_nonneg hn
      (fun _ _ => mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _))

def Node (R L A B j k : ℕ) (h : ℝ → ℝ) (v : ℝ) :=
  ∀ z ∈ Icc (tick j) (tick (j+k)), 1 ≤ tick j*val (force R L A B j) →
    val (force R L A B j) ≤ v-h (v-z)

theorem sum_terms (hc : Continuous h)
    (he : ∀ i : ℕ, i < n → Node R L A B (c+i*k) k h v) :
    val (costSum R L A B c k n) ≤
      ∫ z in -tick (c+n*k)..-tick c, integrand h v z := by
  have hi : Continuous (integrand h v) := by unfold integrand gaussianPDFReal;fun_prop
  unfold costSum
  induction n with
  | zero => simp [val]
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.succ_mul,←Nat.add_assoc,
      ←intervalIntegral.integral_add_adjacent_intervals
        (hi.intervalIntegrable _ (-tick (c+n*k))) (hi.intervalIntegrable _ _)]
    rw [val,Nat.cast_add,add_div,add_comm]
    exact add_le_add (term_bound hc (he n (by omega))) (ih (fun i h => he i (by omega)))

end Cross
end Gap

end Wits.Gaussian.V14.Outer
