/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseShifts
public import WitsBenchmark.V14PhaseEllipseRowsAnalytic
public import WitsBenchmark.V14PhaseEllipseFinalRule

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {y : ℝ} {u : ℂ} {h H : ℝ → ℝ}

theorem source_test_factor (hu : ‖u‖ ≤ 47) (hi : |u.im| ≤ 1.81) (hh : |h y| ≤ 45)
    (q : Bool) :
    ‖testFactor q (h y) y u‖ ≤ 1+100*(|y-u.re|+1.81) := by
  have ht := (displacement_complex (z:=u) y).trans (add_le_add (le_refl _) hi)
  have he : ‖u-(h y:ℂ)‖ ≤ 100 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [hu,hh]
  cases q
  · exact he.trans (by linarith only [abs_nonneg (y-u.re)])
  rw [testFactor,if_pos rfl]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_mul]
  exact add_le_add le_rfl (mul_le_mul he ht (norm_nonneg _) (by norm_num))

theorem source_test_phi (hi : |u.im| ≤ 1.81) (y : ℝ) :
    ‖complexPhi (y-u)‖ ≤ gauss (y-u.re)*9 := by
  rw [exact_envelope,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,
    zero_sub,neg_sq]
  refine mul_le_mul_of_nonneg_left ?_ (bell_positive _).le
  have hh := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hh
  refine (Real.exp_le_exp.mpr (by linarith only [hh] : u.im^2/2 ≤ 2)).trans ?_
  rw [show (2:ℝ)=(2:ℕ)*1 by norm_num,Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le
    (by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 2).trans (by norm_num)

theorem source_test_bound (hu : ‖u‖ ≤ 47) (hi : |u.im| ≤ 1.81)
    (hh : |h y| ≤ 45) (hH : |H y| ≤ columnMax y) (q : Bool) :
    ‖rowValue q h H u y‖ ≤ 10*shifts u.re y := by
  have hx : |u.re| ≤ 47 := (Complex.abs_re_le_norm u).trans hu
  have ha : ‖testFactor q (h y) y u‖ ≤ 252*(1+|y-u.re|) :=
    (source_test_factor hu hi hh q).trans (by linarith only [abs_nonneg (y-u.re)])
  have hb : ‖complexPhi (y-u)‖ ≤ 10*(gauss (y-u.re)*1.005) :=
    (source_test_phi hi y).trans (by linarith only [bell_positive (y-u.re)])
  rw [rowValue,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul ha (mul_le_mul hb hH (abs_nonneg _) ((norm_nonneg _).trans hb))
    (by positivity) (by positivity)).trans ?_
  linarith only [shifts_bound hx y]

def realG (q : ℝ) (h H : ℝ → ℝ) (u : ℝ) :=
  0.04*q - ∫ y, V13.Flow.D (h y) y u * H y

theorem analytic_g {q : ℝ} (hq : |q| ≤ 10^8) (hc : Continuous h) (hd : Continuous H)
    (hh : ∀ y, |h y| ≤ 45) (hH : ∀ y, |H y| ≤ columnMax y) :
    AnalyticColumn (realG q h H) := by
  let G := fun z => ((0.04*q:ℝ):ℂ) - ∫ y, rowValue true h H z y
  refine ⟨G, differentiable_const _ |>.sub (analytic_integral true hc hd hh hH),?_,?_⟩
  · intro x
    have he (y : ℝ) : rowValue true h H x y = (V13.Flow.D (h y) y x * H y:ℝ) := by
      rw [rowValue,testFactor,if_pos rfl,←Complex.ofReal_sub y x,real_phi,V13.Flow.D]
      push_cast
      ring
    simp only [G,realG,he,integral_complex_ofReal,Complex.ofReal_sub]
  intro z hu hi
  have hb := norm_integral_le_of_norm_le ((shifts_integral z.re).1.const_mul (10:ℝ))
    (.of_forall fun y => source_test_bound hu hi (hh y) (hH y) true)
  rw [integral_const_mul] at hb
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.04)]
  linarith only [hq,hb,(shifts_integral z.re).2]

end Ellipse

end Wits.Gaussian.V14.Phase
