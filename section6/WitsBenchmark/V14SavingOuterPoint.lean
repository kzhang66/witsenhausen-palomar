/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterReserve
public import WitsBenchmark.V14SavingOuterTrace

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


variable {θ : ℝ}

def budget (θ : ℝ) := factorFee θ 4.2

theorem budget_small (hθ : 0.61 ≤ θ) : 0 ≤ budget θ ∧ 3.3 * budget θ < 0.001 := by
  have he := reserve hθ
  rw [(max_reserve hθ).csSup_eq] at he
  exact ⟨mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (exp_pos _).le,he⟩

theorem term_nonneg (hl : 0 ≤ u-v) : 0 ≤ Trace.term u (-1.45) 0 v := by
  rw [Trace.term_exp,sub_zero]
  exact mul_nonneg hl (exp_pos _).le

theorem prior_likelihood (hy : 1.5 ≤ y) (hz : y ≤ z) (ha : 0 ≤ a-u)
    (hl : 4.2 ≤ u-v) :
    φ v (a+z) ≤ bell y * exp (-(u-v)*1.5-(u-v)^2/2) := by
  have ht : 0 ≤ y+(u-v) := by linarith
  have hu := pow_le_pow_left₀ ht (show y+(u-v) ≤ a+z-v by linarith) 2
  rw [φ,bell,normalize,normalize,mul_assoc]
  unfold W
  rw [← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) norm_pos.le
  have hh := mul_le_mul_of_nonneg_left hy (show 0 ≤ u-v by linarith)
  linarith only [hu,hh]

theorem relative_factor (hθ : 0.61 ≤ θ) (hl : 4.2 ≤ l) :
    (1+(l+0.46)/θ)^2 * exp (-l*1.5-l^2/2) ≤
      budget θ * (l * exp (-l * -1.45-l^2/2)) := by
  have ht : factorFee θ l ≤ budget θ :=
    (max_reserve hθ).2 (mem_image_of_mem _ hl)
  have hp : 0 < l := by linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ht
    (mul_nonneg hp.le (exp_pos _).le))
  unfold factorFee
  rw [show ∀ (A B C : ℝ), A/l*B*(l*C)=A*(B*C) by intros;field_simp;try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply];ring,← exp_add]
  congr 2
  ring

theorem prior_cost (hθ : 0.61 ≤ θ) (hy : 1.5 ≤ y) (hz : y ≤ z)
    (ha : a-u ∈ Icc (0:ℝ) 0.46) (hl : 4.2 ≤ u-v) :
    φ v (a+z) ≤ bell y * budget θ * Trace.term u (-1.45) 0 v ∧
    (a+θ-v)^2 * φ v (a+z) ≤ θ^2 * (bell y * budget θ * Trace.term u (-1.45) 0 v) := by
  let A := 1+((u-v)+0.46)/θ
  have ht : 0 < θ := by linarith
  have hh : 1 ≤ A := le_add_of_nonneg_right (div_nonneg (by linarith) ht.le)
  have hh' : 1 ≤ A^2 := one_le_pow₀ hh
  have h₁ : 0 ≤ bell y := (phi_pos 0 _).le
  have h₂ : 0 < φ v (a+z) := phi_pos _ _
  have hx : A^2 * φ v (a+z) ≤ bell y * budget θ * Trace.term u (-1.45) 0 v := by
    apply le_trans (mul_le_mul_of_nonneg_left (prior_likelihood hy hz ha.1 hl) (sq_nonneg A))
    rw [Trace.term_exp,sub_zero,mul_left_comm,mul_assoc (bell y)]
    exact mul_le_mul_of_nonneg_left (relative_factor hθ hl) h₁
  refine ⟨(le_mul_of_one_le_left h₂.le hh').trans hx,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left hx (sq_nonneg θ))
  rw [← mul_assoc,← mul_pow]
  have he : θ*A = θ + ((u-v)+0.46) := by unfold A;field_simp
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [ha.1])
    (by rw [he];linarith only [ha.2]) _) h₂.le


end Wits.Gaussian.V14.Geo.OuterTrial
