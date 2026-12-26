/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleLinear

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def pieceSum (a : ℕ → ℝ) (x : ℝ) := ∑ i ∈ Finset.range 96, a i * x^i
def decay (B : ℝ) (n : ℕ) := B * (2/7)^n

theorem geometric_major (B : ℝ) : HasSum (decay B) (B*(1-2/7)⁻¹) :=
  (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/7) (by norm_num)).mul_left B

theorem coefficient_sum {a : ℕ → ℝ} (hb : 0 ≤ B) (h : ∀ i, |a i| ≤ decay B i) :
    ∑ i ∈ Finset.range 96, |a i| ≤ 2*B := by
  have hg := geometric_major B
  apply (Finset.sum_le_sum (s:=Finset.range 96) (fun i _ => h i)).trans
  have he := hg.summable.sum_le_tsum (Finset.range 96) (fun i _ => by unfold decay;positivity)
  rw [hg.tsum_eq] at he
  exact he.trans (by linarith)

theorem series_tail {a : ℕ → ℝ} (h : ∀ i, |a i| ≤ decay B i)
    (hx : |x| ≤ 1) (ha : HasSum (fun i => a i*x^i) y) :
    |y-pieceSum a x| ≤ 1.4*decay B 96 := by
  have ht := (hasSum_nat_add_iff' 96).mpr ha
  have hg := geometric_major (decay B 96)
  have hu : ∀ i, |a (i+96)*x^(i+96)| ≤ decay (decay B 96) i := by
    intro i
    rw [abs_mul,abs_pow]
    apply (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)).trans
    apply (h _).trans
    unfold decay
    rw [pow_add]
    exact le_of_eq (by ring)
  have he : decay B 96 * (1-2/7)⁻¹ = 1.4*decay B 96 := by ring
  rw [← he,abs_le]
  constructor
  · exact hasSum_le (fun i => (abs_le.mp (hu i)).1) hg.neg ht
  exact hasSum_le (fun i => (abs_le.mp (hu i)).2) ht hg

theorem sum_continuous (a : ℕ → ℝ) : Continuous (pieceSum a) := by
  unfold pieceSum
  exact continuous_finsetSum _ (fun _ _ => continuous_const.mul (continuous_id.pow _))

end Wits.Gaussian.Reference.Rule
