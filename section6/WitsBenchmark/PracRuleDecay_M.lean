/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracRuleSector

@[expose] public section

/-! ### PracRuleDecay -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def envBand (j : ℤ) := exp (-|(j:ℝ)|/104000)

theorem env_pos (j : ℤ) : 0 < envBand j := Real.exp_pos _

theorem env_sum : Summable envBand ∧ (∑' j : ℤ, envBand j) ≤ 210000 := by
  let r := exp (-(1:ℝ)/104000)
  have hr : 0 < r := Real.exp_pos _
  have hu : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hg := hasSum_geometric_of_lt_one hr.le hu
  have hp : HasSum (fun n : ℕ => envBand n) (1-r)⁻¹ := by
    convert hg using 1
    funext n
    rw [envBand,Int.cast_natCast,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ))]
    unfold r
    rw [← Real.exp_nat_mul]
    congr 1;ring
  have hn : HasSum (fun n : ℕ => envBand (-(↑n+1))) (r*(1-r)⁻¹) := by
    convert hg.mul_left r using 1
    funext n
    rw [envBand,Int.cast_neg,Int.cast_add,Int.cast_one,Int.cast_natCast,abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
    unfold r
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1;ring
  have hh := HasSum.of_nat_of_neg_add_one (f:=envBand) hp hn
  refine ⟨hh.summable,?_⟩
  have hv : r ≤ 104000/104001 := by
    rw [show r=(exp (1/104000))⁻¹ by unfold r;rw [neg_div,Real.exp_neg]]
    rw [← one_div]
    exact (one_div_le_one_div_of_le (by norm_num) (Real.add_one_le_exp (1/104000))).trans_eq
      (by norm_num)
  rw [hh.tsum_eq,← one_add_mul,← div_eq_mul_inv,div_le_iff₀ (sub_pos.mpr hu)]
  linarith only [hv]

theorem env_sum_scaled {d : ℝ} (hd : 0 ≤ d) :
    (∑' j, d*envBand j) ≤ d*210000 := by
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left env_sum.2 hd

end Wits.Gaussian.Reference.Rule
end
end

/-! ### PracRuleMixture -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {ι : Type} [Fintype ι] {m u : ι → ℝ} {z : ℂ}

structure Cloud (m u : ι → ℝ) : Prop where
  mass : ∀ i, 0 ≤ m i
  signal : ∀ i, |u i| ≤ 65
  total : ∑ i, m i ≤ 864

def bulk (m u : ι → ℝ) (z : ℂ) := ∑ i, ‖wave (m i) (u i) z‖
def mode (m u : ι → ℝ) (k : ℕ) (z : ℂ) :=
  ∑ i, wave (m i) (u i) z * (u i:ℂ)^k

def analyticMass (m u : ι → ℝ) (z : ℂ) := common z * mode m u 0 z
def analyticCost (m u : ι → ℝ) (z : ℂ) :=
  common z * (mode m u 2 z - mode m u 1 z ^ 2 / mode m u 0 z)

theorem mode_zero (m u : ι → ℝ) (z : ℂ) :
    mode m u 0 z = ∑ i, wave (m i) (u i) z := by simp [mode]

theorem bulk_nn (m u : ι → ℝ) (z : ℂ) : 0 ≤ bulk m u z :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem mode_le (h : Cloud m u) (k : ℕ) (z : ℂ) :
    ‖mode m u k z‖ ≤ bulk m u z*65^k := by
  rw [mode,bulk,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (h.signal i) k) (norm_nonneg _)

theorem mode_lower (h : Cloud m u) (hz : |z.im| ≤ 24) :
    bulk m u z/32 ≤ (mode m u 0 z).re := by
  rw [mode_zero,Complex.re_sum,bulk,Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => positive_real (h.mass i) (h.signal i) hz

theorem denominator_nonzero (h : Cloud m u) (hp : ∃ i, m i ≠ 0) (hz : |z.im| ≤ 24) :
    mode m u 0 z ≠ 0 := by
  obtain ⟨i,hi⟩ := hp
  have hh : 0 < ‖wave (m i) (u i) z‖ :=
    norm_pos_iff.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hi) (Complex.exp_ne_zero _))
  have hb : 0 < bulk m u z :=
    hh.trans_le (Finset.single_le_sum (f:=fun i => ‖wave (m i) (u i) z‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  have hh' := (div_pos hb (by norm_num : (0:ℝ)<32)).trans_le (mode_lower h hz)
  intro he
  rw [he,Complex.zero_re] at hh'
  exact (lt_irrefl _ hh')

end Wits.Gaussian.Reference.Rule
end
end
