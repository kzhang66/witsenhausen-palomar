/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracCeil_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Numbers
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

def partialSum (x : ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, x^i/(i.factorial:ℝ)

def tailValue (x : ℝ) (n : ℕ) (u : ℝ) := partialSum x n+x^n/(n.factorial:ℝ)*u

theorem next_value (x : ℝ) (n : ℕ) (u : ℝ) :
    tailValue x (n+1) u = tailValue x n (1+u*x/((n+1:ℕ):ℝ)) := by
  unfold tailValue partialSum
  rw [Finset.sum_range_succ,pow_succ,Nat.factorial_succ,Nat.cast_mul]
  ring

theorem recur_bound (a : ℕ) {b : ℕ} (hb : 0 < b) (j n : ℕ) (he : n+j=18) :
    tailValue ((a:ℝ)/b) 18 2 ≤ tailValue ((a:ℝ)/b) n (amount (horner a b j)) := by
  induction j generalizing n with
  | zero =>
    rw [show n=18 by omega,horner,show amount (2*unit) = 2 by
      rw [amount,Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_right₀ _ unit_r.ne']]
  | succ j ih =>
    have ht := ih (n+1) (by omega)
    rw [next_value _ n] at ht
    have h1 := horner_step a b j hb (by omega)
    rw [show 18-j=n+1 by omega] at h1
    unfold tailValue at ht ⊢
    exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (by positivity)))

theorem degree18 (hx : 0 ≤ x) (hx' : x ≤ 1) : exp x ≤ tailValue x 18 2 := by
  have hh := Real.exp_bound' hx hx' (by decide : 0 < 18)
  refine hh.trans (add_le_add le_rfl ?_)
  norm_num [Nat.factorial]
  linarith only [pow_nonneg hx 18]

theorem exp_upper (a b : ℕ) (hb : 0 < b) (ha : a ≤ 32*b) :
    exp ((a:ℝ)/b) ≤ amount (expUpper a b) := by
  let x := (a:ℝ)/((64*b:ℕ):ℝ)
  have hx : 0 ≤ x := by unfold x;positivity
  have hx' : x ≤ 1 := (div_le_one (by positivity : (0:ℝ) < ((64*b:ℕ):ℝ))).mpr
    (by exact_mod_cast (show a ≤ 64*b by omega))
  have ht := (degree18 hx hx').trans (recur_bound a (show 0 < 64*b by omega) 18 0 rfl)
  simp only [tailValue,partialSum,Finset.range_zero,Finset.sum_empty,Nat.factorial_zero,
    Nat.cast_one,pow_zero,div_one,one_mul,zero_add] at ht
  have h1 := (pow_le_pow_left₀ (Real.exp_pos x).le ht (2^6)).trans (power_bound _ 6)
  rw [← Real.exp_nat_mul,show (((2^6:ℕ):ℝ)*x) = (a:ℝ)/b by unfold x;push_cast;ring] at h1
  exact h1

end Wits.Gaussian.Local.Numbers
