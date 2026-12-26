/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracRuleStrip

@[expose] public section

/-! ### PracRuleTiling -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def tile (j : ℤ) := Ioc (j:ℝ) (j+1)
def realAxis (F : ℂ → ℂ) (x : ℝ) := (F (x:ℂ)).re

theorem tile_cover : ⋃ j : ℤ, tile j = univ := by
  apply eq_univ_of_forall
  intro x
  refine mem_iUnion.mpr ⟨-⌊-x⌋-1,?_⟩
  rw [tile,mem_Ioc]
  push_cast
  constructor <;> linarith only [Int.floor_le (-x),Int.lt_floor_add_one (-x)]

theorem tile_disjoint : Pairwise (Function.onFun Disjoint tile) := by
  intro i j hij
  apply disjoint_left.mpr
  intro x hx hy
  change x ∈ Ioc (i:ℝ) (i+1) at hx
  change x ∈ Ioc (j:ℝ) (j+1) at hy
  rcases lt_or_gt_of_ne hij with h|h
  · linarith only [hx.2,hy.1,show (i:ℝ)+1 ≤ j by exact_mod_cast (show i+1 ≤ j by omega)]
  linarith only [hx.1,hy.2,show (j:ℝ)+1 ≤ i by exact_mod_cast (show j+1 ≤ i by omega)]

theorem tile_change (g : ℝ → ℝ) (j : ℤ) :
    (∫ x in tile j, g x) = ∫ t in Ioc (0:ℝ) 1, g (j+t) := by
  rw [tile,← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_comp_add_left,add_zero]

theorem sample_zero (F : ℂ → ℂ) (j : ℤ) (x : ℝ) :
    sample F 0 j x = realAxis F (j+x) := by
  simp only [sample,iteratedDeriv_zero,realAxis,Complex.ofReal_add,Complex.ofReal_intCast]

variable {F : ℂ → ℂ} {A : ℤ → ℝ}

theorem along_axis (h : StripCap F A) : Continuous (realAxis F) :=
  continuous_iff_continuousAt.mpr fun x =>
    ((h.diff x).differentiableAt (Metric.closedBall_mem_nhds _ (by norm_num))).hasDerivAt.real_of_complex.continuousAt

theorem tile_summable (h : StripCap F A) :
    Summable (fun j : ℤ => ∫ t in Ioc (0:ℝ) 1, ‖sample F 0 j t‖) := by
  apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _ h.summable
  intro j
  have hc := continuous_iff_continuousAt.mpr fun t => (sample_deriv h 0 j t).continuousAt
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖sample F 0 j t‖ ≤ A j := by
    simpa only [multiplier,Nat.factorial_zero,Nat.cast_one,pow_zero,one_mul] using
      sample_bound h 0 j (show |t| ≤ 2 by rw [abs_of_nonneg ht.1];linarith [ht.2])
  have hh := intervalIntegral.integral_mono_on zero_le_one (hc.norm.intervalIntegrable (μ:=volume) _ _)
    intervalIntegrable_const hb
  rw [intervalIntegral.integral_const,sub_zero,one_smul,intervalIntegral.integral_of_le zero_le_one] at hh
  exact hh

end Wits.Gaussian.Reference.Rule
end
end

/-! ### PracRuleTower -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {F : ℂ → ℂ} {A : ℤ → ℝ}

theorem wrap_local (h : StripCap F A) (n : ℕ) (ht : |t| < 2) :
    HasDerivAt (wrapped F n) (wrapped F (n+1) t) t := by
  have hi : t ∈ Ioo (-2:ℝ) 2 := abs_lt.mp ht
  exact hasDerivAt_tsum_of_isPreconnected (g:=sample F n) (g':=sample F (n+1))
    (h.summable.mul_left (multiplier (n+1))) isOpen_Ioo (convex_Ioo (-2:ℝ) 2).isPreconnected
    (fun j t _ => sample_deriv h n j t)
    (fun j _ hy => sample_bound h (n+1) j (abs_lt.mpr hy).le) hi (sample_sum h n ht.le) hi

theorem unit_residue (x : ℝ) : |x-⌊x⌋| < 2 := by
  rw [abs_lt];constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x]

theorem wrapping_smooth (h : StripCap F A) : Tower (wrapped F) := by
  constructor
  · intro n x
    let k := ⌊x⌋
    have he := wrap_local h n (unit_residue x)
    change HasDerivAt (wrapped F n) (wrapped F (n+1) (x-k)) (x-k) at he
    have hd := he.comp x ((hasDerivAt_id' x).sub_const (k:ℝ))
    have ha (n : ℕ) (y : ℝ) : wrapped F n (y-k) = wrapped F n y := by
      simpa only [sub_add_cancel] using (all_shifts F n k (y-k)).symm
    simpa only [Function.comp_def,mul_one,ha] using hd
  intro n t
  simpa only [Int.cast_one] using all_shifts F n 1 t

theorem wrapping_bound (h : StripCap F A) (n : ℕ) (x : ℝ) :
    |wrapped F n x| ≤ multiplier n * ∑' j : ℤ, A j := by
  have ht := (unit_residue x).le
  have he := all_shifts F n ⌊x⌋ (x-⌊x⌋)
  rw [sub_add_cancel] at he
  rw [he,wrapped,← Real.norm_eq_abs,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm (sample_sum h n ht).norm).trans
    (Summable.tsum_le_tsum (fun j => sample_bound h n j ht)
      (sample_sum h n ht).norm (h.summable.mul_left _))

theorem wrapped_error (h : StripCap F A) (k : ℕ) (x : ℝ) :
    |wrapped F 0 x - average (wrapped F 0)| ≤
    multiplier (2*(k+1)) * (∑' j : ℤ, A j)/24^(k+1) :=
  periodic_bound (wrapping_smooth h) k (wrapping_bound h _) x

end Wits.Gaussian.Reference.Rule
end
end
