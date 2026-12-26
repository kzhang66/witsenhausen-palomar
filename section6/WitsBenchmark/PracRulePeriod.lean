/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleMean

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def Tower (g : ℕ → ℝ → ℝ) :=
  (∀ n t, HasDerivAt (g n) (g (n+1) t) t) ∧ ∀ n, Function.Periodic (g n) 1

variable {F : ℕ → ℝ → ℝ}

theorem mean_vanishes (ht : Tower F) (n : ℕ) : average (F (n+1)) = 0 :=
  zero_average (ht.1 n) (continuous_iff_continuousAt.mpr fun z =>
    (ht.1 (n+1) z).continuousAt) (ht.2 n)

theorem periodic_tail (ht : Tower F) (k n : ℕ)
    (hb : ∀ x, |F (n+1+2*k) x| ≤ B) (x : ℝ) : |F (n+1) x| ≤ B/24^k := by
  induction k generalizing n x with
  | zero => simpa using hb x
  | succ k ih =>
    have hh (y) : |F (n+1+1+1) y| ≤ B/24^k := by
      rw [show n+1+1+1 = n+2+1 by omega]
      apply ih
      rw [show n+2+1+2*k=n+1+2*(k+1) by omega]
      exact hb
    have hx := mean_bound (ht.1 (n+1)) (ht.1 (n+1+1)) (ht.2 _) hh x
    rw [mean_vanishes ht n,sub_zero] at hx
    rwa [pow_succ,← div_div]

theorem periodic_bound (ht : Tower F) (k : ℕ)
    (hb : ∀ x, |F (2*(k+1)) x| ≤ B) (x : ℝ) : |F 0 x-average (F 0)| ≤ B/24^(k+1) := by
  rw [pow_succ,← div_div]
  apply mean_bound (ht.1 0) (ht.1 1) (ht.2 0)
  apply periodic_tail ht k 1
  rw [show 1+1+2*k=2*(k+1) by omega]
  exact hb

end Wits.Gaussian.Reference.Rule
