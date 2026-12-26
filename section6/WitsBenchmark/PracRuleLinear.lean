/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleExact

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

theorem rule_sub (xs : List Node) (f g : ℝ → ℝ) :
    applyTo xs (fun t => f t-g t) = applyTo xs f - applyTo xs g := by
  induction xs with
  | nil => simp [applyTo]
  | cons c cs ih => rw [applyTo,applyTo,applyTo,ih];ring

theorem rule_sum (xs : List Node) (s : Finset ℕ) (a : ℕ → ℝ) :
    applyTo xs (fun t => ∑ i ∈ s, a i*t^i) =
      ∑ i ∈ s, a i * applyTo xs (fun t => t^i) := by
  induction xs with
  | nil => simp [applyTo]
  | cons c cs ih =>
    simp only [applyTo,ih,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem rule_abs_aux (h : ∀ t : ℝ, |t| ≤ 1 → |f t| ≤ B)
    {xs : List Node} (hs : ∀ c ∈ xs, c ∈ nodes) :
    |applyTo xs f| ≤ applyTo xs (fun _ => 1) * B := by
  induction xs with
  | nil => simp [applyTo]
  | cons c cs ih =>
    have he := proper (hs c List.mem_cons_self)
    have hw : 0 ≤ weight c := le_trans (by norm_num) he.2.1.le
    rw [applyTo,applyTo,mul_one,add_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hw]
    exact add_le_add (mul_le_mul_of_nonneg_left (h _ he.1.le) hw)
      (ih (fun d hd => hs d (List.mem_cons_of_mem _ hd)))

theorem rule_size (hb : 0 ≤ B) (h : ∀ t : ℝ, |t| ≤ 1 → |f t| ≤ B) :
    |quadrature f| ≤ 2.01*B :=
  (rule_abs_aux h (fun _ he => he)).trans (mul_le_mul_of_nonneg_right total_weights.le hb)

theorem integral_size (h : ∀ t : ℝ, |t| ≤ 1 → |f t| ≤ B) :
    |∫ t in (-1:ℝ)..1, f t| ≤ 2*B := by
  have hv : ∀ t ∈ uIoc (-1:ℝ) 1, ‖f t‖ ≤ B := by
    intro t ht
    rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    exact (Real.norm_eq_abs _).trans_le (h t (abs_le.mpr ⟨ht.1.le,ht.2⟩))
  simpa only [Real.norm_eq_abs,show |(1:ℝ) - -1|=2 by norm_num,mul_comm] using
    intervalIntegral.norm_integral_le_of_norm_le_const hv

end Wits.Gaussian.Reference.Rule
