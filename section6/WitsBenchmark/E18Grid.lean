/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E18Mesh_M
public import WitsBenchmark.CP52Strip
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

/-! The discretization theorems of the arc and wide families, from the modules
V14NewGramBernstein{Receiver, GridReceiver, RowIntegral, WeightedRefit, MinimumMass, Spot, GridRatio, RefitRows, ExtendedRange, ExtendedRefit, SignedGap, BoundaryGap, MaterialGap, RefitTotals}.lean. Definitions and
theorems that already exist in E18Mesh or in CP52Strip are left out. -/

section ModReceiver
-- V14NewGramBernsteinReceiver.lean
open Real Finset MeasureTheory
noncomputable section BodyReceiver
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
open V13.FixedPath Phase.Ellipse.Motion
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option Elab.async false
variable {m n : ℕ} {x y z D B : ℝ}


def localFamily (x : ℝ) : Family 13 :=
  ⟨x,250,0.004*x,Outer.Local13.cuts,Outer.Local13.cells⟩

namespace Family
variable {g : Family m}
def ok (g : Family m) (n : ℕ) (D B : ℝ) :=
  ∀ i : Fin m, FixedCell n g.phase g.rate g.shift D B (g.cuts i.castSucc) (g.cuts i.succ) (g.cells i)
theorem arc (hx : |x| ≤ 1.05) : (arcFamily x).ok 20 21.4 5000 := fixed_arc hx
theorem wide (hx : |x| ≤ 1.05) : (wideFamily x).ok 8 16.25 80 := fixed_wide hx
theorem local13 (hx : |x| ≤ 1.05) : (localFamily x).ok 4 15.83 60 := fixed_local hx


def difference (g : Family m) (y b : ℝ) (i : Fin m) (z : ℝ) :=
  g.joint y i z * (g.r i z-b)

theorem r_cont (g : Family m) (i : Fin m) : Continuous (g.r i) := by
  have hc : Continuous (Outer.trial (g.cells i) g.phase) :=
    continuous_iff_continuousAt.mpr (fun t => (trial_derivative 0 (g.cells i) g.phase t).continuousAt)
  exact hc.sub continuous_const

theorem joint_cont (g : Family m) (y : ℝ) (i : Fin m) : Continuous (g.joint y i) := by
  have hh := g.r_cont i
  unfold joint V13.Flow.gauss density Arithmetic.normal blend
  fun_prop

theorem measurable_fit (g : Family m) : Measurable g.fit := by
  have hr (i : Fin m) : Continuous (Function.uncurry (fun y => g.joint y i)) := by
    have hc := g.r_cont i
    unfold Function.uncurry joint density Arithmetic.normal blend V13.Flow.gauss
    fun_prop
  unfold fit moment total
  apply Measurable.div
  · refine Finset.measurable_sum _ fun i _ => measurable_reference ?_
    exact (hr i).mul ((g.r_cont i).comp continuous_snd)
  exact Finset.measurable_sum _ fun i _ => measurable_reference (hr i)

theorem ok.joint_pos (hg : g.ok n D B) (y : ℝ) (i : Fin m) (z : ℝ) :
    0 < g.joint y i z := by
  have hh : 0 < cutPos g.phase (g.cuts i.succ)-cutPos g.phase (g.cuts i.castSucc) :=
    by linarith only [(hg i).facts.length]
  exact mul_pos (mul_pos (div_pos hh (by norm_num)) (Arithmetic.normal_pos _))
    (mul_pos Wits.Gaussian.norm_pos (exp_pos _))

variable [NeZero m]

theorem ok.total_pos (hg : g.ok n D B) (y : ℝ) : 0 < g.total y := by
  refine sum_pos (fun i _ => ?_) univ_nonempty
  exact intervalIntegral.integral_pos (by norm_num) (g.joint_cont y i).continuousOn
    (fun z _ => (hg.joint_pos y i z).le) ⟨0,by norm_num,hg.joint_pos y i 0⟩

theorem ok.fit_range (hg : g.ok n D B) (y : ℝ) : |g.fit y| ≤ 45 := by
  rw [fit,abs_div,abs_of_pos (hg.total_pos y),div_le_iff₀ (hg.total_pos y),
    moment,total,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun i _ => ?_
  have hc := g.joint_cont y i
  unfold referenceW
  rw [←intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans
    (intervalIntegral.integral_mono_on (by norm_num)
      ((hc.mul (g.r_cont i)).abs.intervalIntegrable _ _)
      ((continuous_const.mul hc).intervalIntegrable _ _) ?_)
  intro z hz
  rw [abs_mul,abs_of_pos (hg.joint_pos y i z),mul_comm]
  exact mul_le_mul_of_nonneg_right ((hg i).facts.signal z (abs_le.mpr hz)).le
    (hg.joint_pos y i z).le

theorem ok.vanish (hg : g.ok n D B) (y : ℝ) :
    ∑ i, referenceW (g.difference y (g.fit y) i) = 0 := by
  have he : g.moment y-g.total y*g.fit y = 0 := by
    rw [fit,mul_div_cancel₀ _ (hg.total_pos y).ne',sub_self]
  rw [←he,moment,total,Finset.sum_mul,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold referenceW difference
  have hc := g.joint_cont y i
  rw [←intervalIntegral.integral_mul_const,←intervalIntegral.integral_sub
    ((hc.fun_mul (g.r_cont i)).intervalIntegrable _ _)
    ((hc.fun_mul continuous_const).intervalIntegrable _ _)]
  simp only [mul_sub]

end Family
end Wits.Gaussian.V14.Interpolation.Bernstein.Tables
end BodyReceiver
end ModReceiver

section ModGridReceiver
-- V14NewGramBernsteinGridReceiver.lean
open Real Finset MeasureTheory
noncomputable section BodyGridReceiver
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
open V13.FixedPath Phase.Ellipse.Motion
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option Elab.async false
variable {m n : ℕ} {x y z D B u : ℝ} {g : Family m}

def gridTotal (g : Family m) (y : ℝ) := ∑ i, discreteW (g.joint y i)
def gridMoment (g : Family m) (y : ℝ) :=
  ∑ i, discreteW (fun z => g.joint y i z*g.r i z)
def grid (g : Family m) (y : ℝ) := g.gridMoment y/g.gridTotal y

theorem measurable_grid (g : Family m) : Measurable g.grid := by
  unfold grid gridMoment gridTotal discreteW joint V13.Flow.gauss
  fun_prop

def cDifference (g : Family m) (y u : ℝ) (i : Fin m) (ξ : ℂ) :=
  let z := path g.phase 0 (g.cells i) ξ-g.shift
  cDensity (cutPos g.phase (g.cuts i.castSucc)) (cutPos g.phase (g.cuts i.succ)) ξ *
    complexPhi (y-z) * (z-u)

theorem ok.discrepancy (hg : g.ok n D B) (hu : |u| ≤ 45) (y : ℝ) (i : Fin m) :
    DiskBound (g.difference y u i) (g.cDifference y u i) (B*2.1*92) where
  diff := by
    have hp := (hg i).disk.holomorphic
    have hm := (hg i).source.diff
    have hφ : Differentiable ℂ (fun ξ => complexPhi
        (y-(path g.phase 0 (g.cells i) ξ-g.shift))) := by
      unfold complexPhi
      fun_prop
    exact (hm.mul hφ.differentiableOn).mul (hp.sub_const _).differentiableOn
  bound := by
    intro ξ hξ
    have hs := (hg i).disk.signal ξ hξ
    have hp := path_limit (hg i).disk (hg i).facts hξ
    have he : ‖path g.phase 0 (g.cells i) ξ-g.shift-u‖ ≤ 92 :=
      (norm_sub_le _ _).trans ((add_le_add hp
        (show ‖(u:ℂ)‖ ≤ 45 by rwa [Complex.norm_real,Real.norm_eq_abs])).trans (by norm_num))
    have hφ : ‖complexPhi (y-(path g.phase 0 (g.cells i) ξ-g.shift))‖ < 2.1 := by
      apply (phi_bound ?_).2
      simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg] using hs.le
    have hm := (hg i).source.bound ξ hξ
    have hB := (norm_nonneg _).trans hm
    simp only [cDifference,norm_mul]
    exact mul_le_mul (mul_le_mul hm hφ.le (norm_nonneg _) hB) he (norm_nonneg _) (by positivity)
  agrees := by
    intro z _
    simp only [cDifference,difference,joint,r,cDensity_real,trial_real,
      ←Complex.ofReal_sub,real_phi,←Complex.ofReal_mul,Complex.ofReal_re]

variable [NeZero m]

theorem ok.grid_pos (hg : g.ok n D B) (y : ℝ) : 0 < g.gridTotal y := by
  refine sum_pos (fun i _ => sum_pos (fun j _ => ?_) univ_nonempty) univ_nonempty
  exact mul_pos (lt_trans (by norm_num) (nodes j).1) (hg.joint_pos y i _)

theorem ok.grid_range (hg : g.ok n D B) (y : ℝ) : |g.grid y| ≤ 45 := by
  rw [grid,abs_div,abs_of_pos (hg.grid_pos y),div_le_iff₀ (hg.grid_pos y),
    gridMoment,gridTotal,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  unfold discreteW
  rw [Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  have hp : 0 < ruleCoeff j*g.joint y i (ruleNode j) :=
    mul_pos (lt_trans (by norm_num) (nodes j).1) (hg.joint_pos y i _)
  rw [←mul_assoc,abs_mul,abs_of_pos hp,mul_comm]
  exact mul_le_mul_of_nonneg_right ((hg i).facts.signal _ (nodes j).2.le).le hp.le

theorem ok.grid_difference (hg : g.ok n D B) (y u : ℝ) :
    ∑ i, discreteW (g.difference y u i) = g.gridTotal y*(g.grid y-u) := by
  rw [mul_sub,grid,mul_div_cancel₀ _ (hg.grid_pos y).ne',gridMoment,gridTotal,
    Finset.sum_mul,←Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold discreteW
  rw [Finset.sum_mul,←Finset.sum_sub_distrib]
  exact sum_congr rfl fun j _ => by unfold difference;ring

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
end BodyGridReceiver
end ModGridReceiver

section ModRowIntegral
-- V14NewGramBernsteinRowIntegral.lean
open Finset Real
noncomputable section BodyRowIntegral
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round
variable {k n : ℕ} {l : List ℤ} {p : Outer.Polynomial}
    {s t u v A B E D M : ℝ} {P F Q R : ℕ → ℝ} {δ X y x : ℝ}

open Recurrence
variable {z w d : ℝ}

variable {r m h a b : ℕ} {f : ℕ → ℕ} {c e : List ℤ}

variable {i j : ℤ} {χ v : List ℤ} {R U q : ℕ}

open V13.FixedPath
variable {ξ : ℂ} {d₀ d₁ x₀ x₁ : ℝ}

open MeasureTheory
variable {χ₀ D₀ : ℝ} {receiver : ℝ → ℝ}


def testComplex (sq : Bool) (receiver : ℝ → ℝ) (x d χ₀ : ℝ) (c e : List ℤ)
    (p : Outer.Polynomial) (ξ : ℂ) :=
  let G := holRow true receiver x χ₀ c e p ξ
  cDensity (cutPos x c) (cutPos x e) ξ * (if sq then G^2 else
    2*G*complexEll x d (cutPos x c) (cutPos x e) (cutVel x d c) (cutVel x d e) p ξ)

theorem FixedCell.row (hf : FixedCell n x d χ₀ D₀ B c e p)
    (hm : Measurable receiver) (hr : ∀ y, |receiver y| ≤ 45) (force : Bool) :
    DiskBound (givenRow force receiver x χ₀ c e p) (holRow force receiver x χ₀ c e p) (10^5) :=
  row_disk hf.disk hf.facts hf.length hf.shift hm hr force

theorem FixedCell.test (hf : FixedCell n x d χ₀ D₀ B c e p)
    (hm : Measurable receiver) (hr : ∀ y, |receiver y| ≤ 45) (sq : Bool) :
    DiskBound (testReal sq receiver x d χ₀ c e p) (testComplex sq receiver x d χ₀ c e p)
      (B*(10^5)^2) where
  diff := by
    have h₁ := (hf.row hm hr true).diff
    have h₂ := hf.disk.speed.differentiableOn (s:=Metric.closedBall 0 3.5)
    have h₃ := hf.source.diff
    apply h₃.mul
    cases sq
    · exact (h₁.const_mul _).mul h₂
    exact h₁.pow _
  agrees := by
    intro z _
    simp only [testReal,testComplex,cDensity_real,holRow_real,complexEll_real,physicalEll]
    cases sq <;> simp [pow_two]
  bound := by
    intro ξ hξ
    have hg := (hf.row hm hr true).bound ξ hξ
    have ht := hf.source.bound ξ hξ
    have he := hf.disk.ell ξ hξ
    simp only [testComplex,norm_mul]
    refine mul_le_mul ht ?_ (norm_nonneg _) ((norm_nonneg _).trans ht)
    split
    · rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hg _
    rw [norm_mul,norm_mul,Complex.norm_ofNat]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 2))
      he.le (norm_nonneg _) (by norm_num)).trans (by norm_num)

def totalError {m : ℕ} (g : Fin m → ℝ → ℝ) :=
  ∑ i, |discreteW (g i)-referenceW (g i)|

theorem rule_sum {m : ℕ} {g : Fin m → ℝ → ℝ} {G : Fin m → ℂ → ℂ}
    (hg : ∀ i, DiskBound (g i) (G i) B) :
    totalError g ≤ m*(B*ruleBudget) := by
  unfold totalError
  refine (sum_le_sum (fun i _ => disk_error (hg i))).trans_eq ?_
  simp

def integratedError {m : ℕ} (sq : Bool) (receiver : ℝ → ℝ) (x d χ₀ : ℝ)
    (u : Fin (m+1) → List ℤ) (v : Fin m → Outer.Polynomial) :=
  totalError (fun i : Fin m => testReal sq receiver x d χ₀ (u i.castSucc) (u i.succ) (v i))

theorem integrated_arc (hx : |x| ≤ 1.05)
    (hm : Measurable receiver) (hr : ∀ y, |receiver y| ≤ 45) (sq : Bool) :
    integratedError sq receiver x (2/pin) ((1+x)*pin/2)
      Outer.Arc.cuts Outer.Arc.cells < 3e-37 :=
  (rule_sum (fun i => (fixed_arc hx i).test hm hr sq)).trans_lt (by norm_num [ruleBudget])

theorem integrated_wide (hx : |x| ≤ 1.05)
    (hm : Measurable receiver) (hr : ∀ y, |receiver y| ≤ 45) (sq : Bool) :
    integratedError sq receiver x 6.25 (0.16*x)
      Outer.Wide13.cuts Outer.Wide13.cells < 3e-37 :=
  (rule_sum (fun i => (fixed_wide hx i).test hm hr sq)).trans_lt (by norm_num [ruleBudget])

theorem integrated_local (hx : |x| ≤ 1.05)
    (hm : Measurable receiver) (hr : ∀ y, |receiver y| ≤ 45) (sq : Bool) :
    integratedError sq receiver x 250 (0.004*x)
      Outer.Local13.cuts Outer.Local13.cells < 3e-39 :=
  (rule_sum (fun i => (fixed_local hx i).test hm hr sq)).trans_lt (by norm_num [ruleBudget])

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables
end BodyRowIntegral
end ModRowIntegral

section ModWeightedRefit
-- V14NewGramBernsteinWeightedRefit.lean
open Real Finset MeasureTheory
noncomputable section BodyWeightedRefit
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
open V13.FixedPath Phase.Ellipse.Motion
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option Elab.async false
variable {m n : ℕ} {x y z D B u : ℝ} {g : Family m}
variable [NeZero m]

theorem ok.refit (hg : g.ok n D B) (y : ℝ) :
    g.gridTotal y * |g.grid y-g.fit y| ≤ m*(B*2.1*92*ruleBudget) := by
  have hs := rule_sum (hg.discrepancy (hg.fit_range y) y)
  rw [←abs_of_pos (hg.grid_pos y),←abs_mul,←hg.grid_difference,
    ←sub_zero (∑ i, discreteW (g.difference y (g.fit y) i)),
    ←hg.vanish y,←Finset.sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans hs

theorem arc_refit (hx : |x| ≤ 1.05) (y : ℝ) :
    (arcFamily x).gridTotal y * |(arcFamily x).grid y-(arcFamily x).fit y| < 2e-43 :=
  ((arc hx).refit y).trans_lt (by norm_num [ruleBudget])

theorem wide_refit (hx : |x| ≤ 1.05) (y : ℝ) :
    (wideFamily x).gridTotal y * |(wideFamily x).grid y-(wideFamily x).fit y| < 8e-47 :=
  ((wide hx).refit y).trans_lt (by norm_num [ruleBudget])

theorem local_refit (hx : |x| ≤ 1.05) (y : ℝ) :
    (localFamily x).gridTotal y * |(localFamily x).grid y-(localFamily x).fit y| < 6e-47 :=
  ((local13 hx).refit y).trans_lt (by norm_num [ruleBudget])

def both (g : Family m) (b : ℝ) :=
  ∀ sq : Bool,
    integratedError sq g.fit g.phase g.rate g.shift g.cuts g.cells < b ∧
    integratedError sq g.grid g.phase g.rate g.shift g.cuts g.cells < b

theorem arc_both (hx : |x| ≤ 1.05) : (arcFamily x).both 3e-37 := fun sq =>
  ⟨integrated_arc hx (arcFamily x).measurable_fit (arc hx).fit_range sq,
   integrated_arc hx (arcFamily x).measurable_grid (arc hx).grid_range sq⟩

theorem wide_both (hx : |x| ≤ 1.05) : (wideFamily x).both 3e-37 := fun sq =>
  ⟨integrated_wide hx (wideFamily x).measurable_fit (wide hx).fit_range sq,
   integrated_wide hx (wideFamily x).measurable_grid (wide hx).grid_range sq⟩

theorem local_both (hx : |x| ≤ 1.05) : (localFamily x).both 3e-39 := fun sq =>
  ⟨integrated_local hx (localFamily x).measurable_fit (local13 hx).fit_range sq,
   integrated_local hx (localFamily x).measurable_grid (local13 hx).grid_range sq⟩

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
end BodyWeightedRefit
end ModWeightedRefit

section ModMinimumMass
-- V14NewGramBernsteinMinimumMass.lean
open Real Finset MeasureTheory
noncomputable section BodyMinimumMass
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
open V13.FixedPath Phase.Ellipse.Motion
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option Elab.async false
variable {m n : ℕ} {x y z D B u : ℝ} {g : Family m}
variable {j : Fin 48} {a b r : ℝ}

theorem point_cap (ha : |a| ≤ u) (hb : |b| ≤ u) (hz : |z| ≤ 1) : |blend a b z| ≤ u := by
  have h₀ := (abs_of_nonneg (sub_nonneg.mpr (abs_le.mp hz).2)).le
  have h₁ : |1+z| ≤ 1+z := (abs_of_nonneg (by linarith only [(abs_le.mp hz).1])).le
  exact Round.div_bound (Round.binary_sum (Round.mul_bound h₀ ha) (Round.mul_bound h₁ hb))
    (by norm_num) (by linarith only)

theorem unit_low : 0.39 ≤ Arithmetic.unit := by
  have h : √(2*π) ≤ 2.56 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [Real.pi_lt_d2]⟩
  unfold Arithmetic.unit
  exact (le_div_iff₀ (by positivity : 0 < √(2*π))).mpr (by linarith only [h])

theorem lower (j : Fin 48) (k : ℕ) (h₀ : 0 ≤ r) (hL : r ≤ b-a)
    (ha : |a| ≤ u) (hb : |b| ≤ u) (hu : u^2 ≤ 50*k)
    (hM : D < 0.003*(r/10*(0.39*(1/(2.72:ℝ)^k)))) :
    D < ruleCoeff j*density a b (ruleNode j) := by
  let t := blend a b (ruleNode j)
  have ht : |t| ≤ u := point_cap ha hb (nodes j).2.le
  have ht' : t^2/50 ≤ (k:ℝ)*1 := by
    linarith only [hu,sq_le_sq.mpr (ht.trans (le_abs_self u))]
  have h₁ := Real.exp_le_exp.mpr ht'
  rw [exp_nat_mul] at h₁
  have h₂ := h₁.trans (pow_le_pow_left₀ (exp_pos _).le
    (show exp 1 ≤ 2.72 from exp_one_lt_d9.le.trans (by norm_num)) k)
  have he : 1/(2.72:ℝ)^k ≤ exp (-(t/5)*(t/5)/2) := by
    rw [show -(t/5)*(t/5)/2 = -(t^2/50) by ring,exp_neg]
    exact (one_div_le_one_div_of_le (exp_pos _) h₂).trans_eq (by rw [one_div])
  have hg : 0.39*(1/(2.72:ℝ)^k) ≤ Arithmetic.normal (t/5) :=
    mul_le_mul unit_low he (by positivity) Arithmetic.unit_pos.le
  have hd := mul_le_mul (div_le_div_of_nonneg_right hL (by norm_num : (0:ℝ) ≤ 10))
    hg (by positivity) (by linarith only [hL,h₀])
  exact hM.trans_le (mul_le_mul (nodes j).1.le hd (by positivity)
    (lt_trans (by norm_num) (nodes j).1).le)

def radius {m : ℕ} (hi : ℕ) (cuts : Fin (m+1) → List ℤ) :=
  (List.finRange (m+1)).all (fun i => valueCheck 210 hi (cuts i))

theorem radius_arc : radius 4401 Outer.Arc.cuts=true := by decide +kernel
theorem radius_wide : radius 4941 Outer.Wide13.cuts=true := by decide +kernel
theorem radius_local : radius 4941 Outer.Local13.cuts=true := by decide +kernel

theorem radius_actual {v : Fin (m+1) → List ℤ} {p : Fin m → Outer.Polynomial}
    {hi : ℕ} (ht : checked n v p=true) (hr : radius hi v=true)
    (hx : |x| ≤ 1.05) (i : Fin (m+1)) :
    |cutPos x (v i)| ≤ (hi:ℝ)/100 := by
  rw [←cut_value]
  exact (checked_value (((certified ht).1 i).1) hx (hx.trans (by norm_num))
    (List.all_eq_true.mp hr i (List.mem_finRange i))).le

def nodeMass (g : Family m) (i : Fin m) (j : Fin 48) :=
  ruleCoeff j*density (cutPos g.phase (g.cuts i.castSucc))
    (cutPos g.phase (g.cuts i.succ)) (ruleNode j)

theorem arc_minimum (hx : |x| ≤ 1.05) (i : Fin 12) (j : Fin 48) :
    4e-21 < (arcFamily x).nodeMass i j := by
  have h := radius_actual twelve radius_arc hx
  exact lower j 39 (by norm_num : (0:ℝ) ≤ 3.48) ((fixed_arc hx i).facts.length)
    (h i.castSucc) (h i.succ) (by norm_num) (by norm_num)

theorem wide_minimum (hx : |x| ≤ 1.05) (i : Fin 13) (j : Fin 48) :
    3e-25 < (wideFamily x).nodeMass i j := by
  have h := radius_actual Tables.wide radius_wide hx
  exact lower j 49 (by norm_num) ((real_wide hx).length i).1.le
    (h i.castSucc) (h i.succ) (by norm_num) (by norm_num)

theorem local_minimum (hx : |x| ≤ 1.05) (i : Fin 13) (j : Fin 48) :
    3e-25 < (localFamily x).nodeMass i j := by
  have h := radius_actual Tables.local13 radius_local hx
  exact lower j 49 (by norm_num) ((real_local hx).length i).1.le
    (h i.castSucc) (h i.succ) (by norm_num) (by norm_num)

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
end BodyMinimumMass
end ModMinimumMass

section ModSpot
-- V14NewGramBernsteinSpot.lean
open Finset Real
noncomputable section BodySpot
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round
variable {k n : ℕ} {l : List ℤ} {p : Outer.Polynomial}
    {s t u v A B E D M : ℝ} {P F Q R : ℕ → ℝ} {δ X y x : ℝ}

open Recurrence
variable {z w d : ℝ}

variable {r m h a b : ℕ} {f : ℕ → ℕ} {c e : List ℤ}

variable {i j : ℤ} {χ v : List ℤ} {R U q : ℕ}

open V13.FixedPath
variable {ξ : ℂ} {d₀ d₁ x₀ x₁ : ℝ}

open MeasureTheory
variable {χ₀ D₀ : ℝ} {receiver : ℝ → ℝ}

open Phase.Ellipse.Motion






theorem endpoint_node (hz : z= -1 ∨ z=1) :
    ∃ j, |z-ruleNode j| ≤ 1/800 := by
  rcases hz with rfl|rfl
  · refine ⟨0,?_⟩
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (abs_lt.mp (nodes 0).2).1.le)]
    exact Phase.Ellipse.Motion.endpoints.1.le
  refine ⟨47,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (abs_lt.mp (nodes 47).2).2.le)]
  exact Phase.Ellipse.Motion.endpoints.2.le

theorem incident (hg : EncoderFacts n x d χ₀ c e p)
    (hl : cutPos x e-cutPos x c ≤ 12.2) (hz : z= -1 ∨ z=1) :
    ∃ j, |blend (cutPos x c) (cutPos x e) z-
      blend (cutPos x c) (cutPos x e) (ruleNode j)| ≤ 0.00904 ∧
        |Outer.trial p x z-Outer.trial p x (ruleNode j)| ≤ 0.0006 := by
  obtain ⟨j,hj⟩ := endpoint_node hz
  have h₀ : |z| ≤ 1.25 := by rcases hz with rfl|rfl <;> norm_num
  refine ⟨j,?_,(spatial_lip hg.spatial h₀ ((nodes j).2.le.trans (by norm_num))).trans
    (by linarith only [hj])⟩
  have h₁ : |cutPos x e-cutPos x c| ≤ 12.2 :=
    (abs_of_nonneg (by linarith only [hg.length])).le.trans hl
  rw [show blend (cutPos x c) (cutPos x e) z - blend (cutPos x c) (cutPos x e) (ruleNode j) =
      (z-ruleNode j)*(cutPos x e-cutPos x c)/2 by unfold blend;ring]
  exact div_bound (mul_bound hj h₁) (by norm_num) (by norm_num)

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables
end BodySpot
end ModSpot

section ModGridRatio
-- V14NewGramBernsteinGridRatio.lean
open Real Finset MeasureTheory
noncomputable section BodyGridRatio
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
open V13.FixedPath Phase.Ellipse.Motion
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option Elab.async false
variable {m n : ℕ} {x y z D B u : ℝ} {g : Family m}
open V13.Flow
variable {u₀ a b R E : ℝ} {i : Fin m}

theorem bell_shift (y u a : ℝ) :
    gauss (y-u) = Real.exp (((y-a)^2-(y-u)^2)/2) * gauss (y-a) := by
  unfold gauss
  rw [mul_left_comm,←Real.exp_add]
  congr 2
  ring

theorem relative_phi (hy : |y| ≤ 60) (ha : |a| ≤ 45) (hu : |u-a| ≤ 0.04) :
    gauss (y-u) ≤ 80*gauss (y-a) := by
  have hh := Round.mul_bound hu ((abs_sub y a).trans (add_le_add hy ha))
  have he : ((y-a)^2-(y-u)^2)/2 ≤ (4:ℕ)*1+(0.2:ℝ) := by
    push_cast
    nlinarith only [(abs_le.mp hh).2,sq_nonneg (u-a)]
  have hφ := exp_le_exp.mpr he
  rw [exp_add,exp_nat_mul] at hφ
  rw [bell_shift y u a]
  have hp : 0 < gauss (y-a) := mul_pos Wits.Gaussian.norm_pos (exp_pos _)
  exact mul_le_mul_of_nonneg_right (hφ.trans ((mul_le_mul
    (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le _)
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
    (exp_pos _).le (by norm_num)).trans (by norm_num))) hp.le

theorem ok.one_node (hg : g.ok n D B) (y : ℝ) (i : Fin m) (j : Fin 48) :
    g.nodeMass i j * gauss (y-g.r i (ruleNode j)) ≤ g.gridTotal y := by
  have hp (k : Fin m) (l : Fin 48) : 0 ≤ ruleCoeff l*g.joint y k (ruleNode l) :=
    mul_nonneg (lt_trans (by norm_num) (nodes l).1).le (hg.joint_pos y k _).le
  have hs : ruleCoeff j*g.joint y i (ruleNode j) ≤ discreteW (g.joint y i) :=
    single_le_sum (fun l _ => hp i l) (mem_univ j)
  rw [joint,←mul_assoc] at hs
  exact hs.trans (single_le_sum (f:=fun k => discreteW (g.joint y k))
    (fun k _ => sum_nonneg (fun l _ => hp k l)) (mem_univ i))

theorem ok.near_ratio (hg : g.ok n D B) (hM : ∀ j, R < g.nodeMass i j)
    (hy : |y| ≤ 60) (hz : |z| ≤ 1.15) :
    R*gauss (y-g.r i z) ≤ 80*g.gridTotal y := by
  obtain ⟨j,hj⟩ := nearby (hg i).facts hz
  have he : |g.r i z-g.r i (ruleNode j)| ≤ 0.04 := by
    rw [r,r,sub_sub_sub_cancel_right]
    exact hj.le.trans (by norm_num)
  have h₁ := relative_phi hy ((hg i).facts.signal _ (nodes j).2.le).le he
  have hp : 0 ≤ g.nodeMass i j := by
    have hh := (hg i).facts.length
    exact mul_nonneg (lt_trans (by norm_num) (nodes j).1).le
      (mul_nonneg (div_nonneg (by linarith only [hh]) (by norm_num)) (Arithmetic.normal_pos _).le)
  have h₂ := mul_le_mul (hM j).le h₁ (mul_pos Wits.Gaussian.norm_pos (exp_pos _)).le hp
  rw [mul_left_comm (g.nodeMass i j)] at h₂
  exact h₂.trans (mul_le_mul_of_nonneg_left (hg.one_node _ _ _) (by norm_num))

theorem ok.cut_ratio (hg : g.ok n D B) (hl : cutPos g.phase (g.cuts i.succ) -
    cutPos g.phase (g.cuts i.castSucc) ≤ 12.2)
    (hK : 10/9 ≤ R*(0.003*((cutPos g.phase (g.cuts i.succ)-
      cutPos g.phase (g.cuts i.castSucc))/2))) (hR : 0 ≤ R)
    (hy : |y| ≤ 60) (hz : z= -1 ∨ z=1) :
    let t := blend (cutPos g.phase (g.cuts i.castSucc)) (cutPos g.phase (g.cuts i.succ)) z
    Arithmetic.normal (t/5)/5*gauss (y-g.r i z) ≤ R*g.gridTotal y := by
  let f := (hg i).facts
  let w := blend (cutPos g.phase (g.cuts i.castSucc)) (cutPos g.phase (g.cuts i.succ))
  let L := cutPos g.phase (g.cuts i.succ)-cutPos g.phase (g.cuts i.castSucc)
  obtain ⟨j,hj,ha⟩ := incident f hl hz
  let v := w (ruleNode j)
  let a := g.r i (ruleNode j)
  let u := g.r i z
  let τ := (v^2-(w z)^2)/50 + ((y-a)^2-(y-u)^2)/2
  have hz' : |z| ≤ 1 := by rcases hz with rfl|rfl <;> norm_num
  have h₁ : |u-a| ≤ 0.0006 := by
    unfold u a r
    rw [sub_sub_sub_cancel_right]
    exact ha
  have h₂ : τ ≤ 0.1 := factor_exponents (point_cap f.x₀ f.x₁ hz')
    (point_cap f.x₀ f.x₁ (nodes j).2.le) hj (f.signal _ hz').le
    (f.signal _ (nodes j).2.le).le h₁ hy rfl
  have h₃ : exp τ ≤ R*(ruleCoeff j*(L/2)) := by
    have he := (exp_le_exp.mpr h₂).trans
      (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
    have hL : 0 ≤ L/2 := by unfold L;linarith only [f.length]
    exact he.trans ((by norm_num : (1:ℝ)/(1-0.1) ≤ 10/9).trans
      (hK.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (nodes j).1.le hL) hR)))
  have h₄ : Arithmetic.normal (w z/5)/5*gauss (y-u) =
      exp τ*(Arithmetic.normal (v/5)/5*gauss (y-a)) := by
    unfold Arithmetic.normal gauss
    rw [show τ = (-(w z/5)*(w z/5)/2-((y-u)^2/2)) -
      (-(v/5)*(v/5)/2-((y-a)^2/2)) by unfold τ;ring,exp_sub]
    simp only [sub_eq_add_neg,exp_add]
    field_simp
  have h₅ := mul_nonneg (div_nonneg (Arithmetic.normal_pos (v/5)).le (by norm_num : (0:ℝ) ≤ 5))
    (show 0 ≤ gauss (y-a) from (mul_pos Wits.Gaussian.norm_pos (exp_pos _)).le)
  change Arithmetic.normal (w z/5)/5*gauss (y-u) ≤ _
  rw [h₄]
  refine (mul_le_mul_of_nonneg_right h₃ h₅).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hg.one_node y i j) hR)
  change R*(ruleCoeff j*(L/2))*(Arithmetic.normal (v/5)/5*gauss (y-a)) ≤
      R*(ruleCoeff j*(L/10*Arithmetic.normal (v/5))*gauss (y-a))
  exact le_of_eq (by ring)

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
end BodyGridRatio
end ModGridRatio

section ModRefitRows
-- V14NewGramBernsteinRefitRows.lean
open Real Finset MeasureTheory
noncomputable section BodyRefitRows
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
open V13.FixedPath Phase.Ellipse.Motion
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option Elab.async false
variable {m n : ℕ} {x y z D B u : ℝ} {g : Family m}
open V13.Flow
variable [NeZero m]
variable {K E R w : ℝ}

def lip (force : Bool) : ℝ := if force then 10^4 else 200

theorem ok.row_gap (hg : g.ok n D B) (hu : |u| ≤ 45) (hy : |y| ≤ 60)
    (hw : 0 ≤ w) (hR : 0 ≤ R)
    (hφ : w*gauss (y-u) ≤ R*g.gridTotal y)
    (he : g.gridTotal y * |g.grid y-g.fit y| ≤ E) (force : Bool) :
    w * |rowPart force g.fit u y-rowPart force g.grid u y| ≤ lip force*(R*E) := by
  have h₀ := factor_lipschitz hu hy (hg.fit_range y) (hg.grid_range y)
  have h₁ : 0 ≤ gauss (y-u) := (mul_pos Wits.Gaussian.norm_pos (exp_pos _)).le
  have h₂ := mul_le_mul_of_nonneg_right hφ (abs_nonneg (g.grid y-g.fit y))
  rw [mul_assoc R] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left he hR)
  have h₄ : 0 ≤ lip force := by unfold lip; split <;> norm_num
  let f (t : ℝ) := if force then forceFactor u y t else lossFactor u t
  have h₅ : |f (g.fit y)-f (g.grid y)| ≤ lip force*|g.grid y-g.fit y| := by
    rw [abs_sub_comm (g.grid y)]
    cases force
    · exact h₀.2
    exact h₀.1
  unfold rowPart
  rw [←sub_mul,abs_mul,abs_of_nonneg h₁]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₅ h₁) hw).trans
    ((le_of_eq (by ring : w*(lip force*|g.grid y-g.fit y| * gauss (y-u)) =
        lip force*(w*gauss (y-u)*|g.grid y-g.fit y|))).trans
      (mul_le_mul_of_nonneg_left h₃ h₄))

theorem ok.short_gap (hg : g.ok n D B) (hu : |u| ≤ 45)
    (hw : 0 < w) (hR : 0 ≤ R)
    (hφ : ∀ y, |y| ≤ 60 → w*gauss (y-u) ≤ R*g.gridTotal y)
    (he : ∀ y, g.gridTotal y*|g.grid y-g.fit y| ≤ E) (force : Bool) (x : ℝ) :
    w*|shortRow force g.fit x u-shortRow force g.grid x u| ≤ lip force*(R*E)*120 := by
  have hi := (row_integrable g.measurable_fit hg.fit_range hu force).intervalIntegrable
    (a:=(-60:ℝ)) (b:=60)
  have hj := (row_integrable g.measurable_grid hg.grid_range hu force).intervalIntegrable
    (a:=(-60:ℝ)) (b:=60)
  rw [shortRow,shortRow,add_sub_add_left_eq_sub,←intervalIntegral.integral_sub hi hj,
    ←abs_of_pos hw,←abs_mul,←intervalIntegral.integral_const_mul,←Real.norm_eq_abs,
    show (120:ℝ)=|(60:ℝ)- -60| by norm_num]
  refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
  intro y hy
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hw]
  have hh : |y| ≤ 60 := abs_le.mpr (by
    rw [Set.uIoc_of_le (by norm_num : (-60:ℝ)≤60)] at hy
    exact ⟨hy.1.le,hy.2⟩)
  exact hg.row_gap hu hh hw.le hR (hφ y hh) (he y) force

theorem ok.full_gap (hg : g.ok n D B) (hu : |u| ≤ 45)
    (hw : 0 < w) (hR : 0 ≤ R)
    (hφ : ∀ y, |y| ≤ 60 → w*gauss (y-u) ≤ R*g.gridTotal y)
    (he : ∀ y, g.gridTotal y*|g.grid y-g.fit y| ≤ E) (force : Bool) (x : ℝ) :
    w*|row0 force g.fit x u-row0 force g.grid x u| ≤ 2e-42*w+lip force*(R*E)*120 := by
  have h₁ := real_trunc g.measurable_fit hg.fit_range hu force x
  have h₂ := real_trunc g.measurable_grid hg.grid_range hu force x
  rw [abs_sub_comm] at h₂
  have h₃ := hg.short_gap hu hw hR hφ he force x
  have h₄ := Round.chain h₁.le
    (Round.chain (le_refl |shortRow force g.fit x u-shortRow force g.grid x u|) h₂.le)
  linarith only [mul_le_mul_of_nonneg_left h₄ hw.le,h₃]

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
end BodyRefitRows
end ModRefitRows

section ModExtendedRange
-- V14NewGramBernsteinExtendedRange.lean
open Real Finset MeasureTheory
noncomputable section BodyExtendedRange
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
open V13.FixedPath Phase.Ellipse.Motion
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option Elab.async false
variable {m n : ℕ} {x y z D B u : ℝ} {g : Family m}

theorem raw_wide : controls 4495 480 (fun _ => 10) offsetWide
    Outer.Wide13.cuts Outer.Wide13.cells = true := by decide +kernel

def centerRange (g : Family m) :=
  ∀ (i : Fin m) (z : ℝ), |z| ≤ 1 → |g.r i z| ≤ 44.95

theorem wide_center (hx : |x| ≤ 1.05) : (wideFamily x).centerRange := by
  intro i z hz
  have hh := all_control hx Tables.wide (real_wide hx) (by decide +kernel) raw_wide i
  rw [offsetWide,offset_value] at hh
  have he : Outer.ordinate 0+x*Outer.ordinate 128000000000000000000 = 0.16*x := by
    norm_num [Outer.ordinate,Outer.scale];ring
  rw [he] at hh
  exact (hh.signal z hz).le.trans (by norm_num)

theorem local_center (hx : |x| ≤ 1.05) : (localFamily x).centerRange := by
  intro i z hz
  have hh := all_control hx Tables.local13 (real_local hx) (by decide +kernel) raw_local i
  rw [offsetLocal,offset_value] at hh
  have he : Outer.ordinate 0+x*Outer.ordinate 3200000000000000000 = 0.004*x := by
    norm_num [Outer.ordinate,Outer.scale];ring
  rw [he] at hh
  exact (hh.signal z hz).le.trans (by norm_num)

theorem arc_center (hx : |x| ≤ 1.05) : (arcFamily x).centerRange :=
  fun i z hz => ((arc_controls hx i).signal z hz).le.trans (by norm_num)

theorem extended (hg : g.ok n D B) (hc : g.centerRange) (hz : |z| ≤ 1.15) (i : Fin m) :
    |g.r i z| ≤ 45 := by
  obtain ⟨j,hj⟩ := nearby (hg i).facts hz
  have he : |g.r i z-g.r i (ruleNode j)| ≤ 0.038 := by
    rw [r,r,sub_sub_sub_cancel_right]
    exact hj.le
  exact (Round.transport he (hc i _ (nodes j).2.le)).trans (by norm_num)

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
end BodyExtendedRange
end ModExtendedRange

section ModExtendedRefit
-- V14NewGramBernsteinExtendedRefit.lean
open Real Finset MeasureTheory
noncomputable section BodyExtendedRefit
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
open V13.FixedPath Phase.Ellipse.Motion
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option Elab.async false
variable {m n : ℕ} {x y z D B u : ℝ} {g : Family m}
open V13.Flow


def edgeDensity (g : Family m) (i : Fin m) (z : ℝ) :=
  Arithmetic.normal (g.input i z/5)/5

theorem ok.incident_ratio (hg : g.ok n D B) (hy : |y| ≤ 60)
    (i : Fin m) (hz : z= -1 ∨ z=1) :
    g.edgeDensity i z*gauss (y-g.r i z) ≤ 500*g.gridTotal y :=
  hg.cut_ratio (hg i).length (by linarith only [(hg i).facts.length]) (by norm_num) hy hz

theorem local_incident_ratio (hx : |x| ≤ 1.05) (hy : |y| ≤ 60)
    (i : Fin 13) (hz : z= -1 ∨ z=1) :
    (localFamily x).edgeDensity i z*gauss (y-(localFamily x).r i z) ≤
      200*(localFamily x).gridTotal y := by
  have h₀ : 6.58 ≤ cutPos (localFamily x).phase ((localFamily x).cuts i.succ)-
      cutPos (localFamily x).phase ((localFamily x).cuts i.castSucc) :=
    le_trans (by norm_num : (6.58:ℝ) ≤ ((658:ℕ):ℝ)/100) ((real_local hx).length i).1.le
  exact (local13 hx).cut_ratio ((local13 hx i).length)
    (by linarith only [h₀]) (by norm_num) hy hz


def extensionError (g : Family m) :=
  ∀ (i : Fin m) (z : ℝ), |z| ≤ 1.15 → |g.pointG g.fit i z-g.pointG g.grid i z| < 4e-14

variable [NeZero m]
theorem ok.extension_charge {R E : ℝ} (hg : g.ok n D B) (hc : g.centerRange)
    (hm : ∀ i j, R < g.nodeMass i j) (hR : 0 < R)
    (he : ∀ y, g.gridTotal y*|g.grid y-g.fit y| ≤ E)
    (hE : 2e-42*R+10^4*(80*E)*120 < R*4e-14) :
    g.extensionError := by
  intro i z hz
  have hu := extended hg hc hz i
  have hf := hg.full_gap hu hR (show (0:ℝ) ≤ 80 by norm_num)
    (fun _ hy => hg.near_ratio (hm i) hy hz) he true (g.input i z-g.shift)
  exact lt_of_mul_lt_mul_left (hf.trans_lt hE) hR.le

theorem arc_extension_error (hx : |x| ≤ 1.05) : (arcFamily x).extensionError :=
  (arc hx).extension_charge (arc_center hx) (arc_minimum hx) (by norm_num)
    (fun y => (arc_refit hx y).le) (by norm_num)

theorem wide_extension_error (hx : |x| ≤ 1.05) : (wideFamily x).extensionError :=
  (wide hx).extension_charge (wide_center hx) (wide_minimum hx) (by norm_num)
    (fun y => (wide_refit hx y).le) (by norm_num)

theorem local_extension_error (hx : |x| ≤ 1.05) : (localFamily x).extensionError :=
  (local13 hx).extension_charge (local_center hx) (local_minimum hx) (by norm_num)
    (fun y => (local_refit hx y).le) (by norm_num)

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
end BodyExtendedRefit
end ModExtendedRefit

section ModMoment
-- V14NewGramBernsteinMoment.lean has this bound; a direct proof avoids its large import closure.
theorem Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic.normal_cap (x : ℝ) :
    Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic.normal x ≤ 0.4 := by
  have hu : Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic.unit ≤ 0.4 := by
    unfold Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic.unit
    rw [div_le_iff₀ (by positivity)]
    have h : (2.5:ℝ) ≤ Real.sqrt (2*Real.pi) :=
      Real.le_sqrt_of_sq_le (by linarith only [Real.pi_gt_d4])
    linarith only [h]
  have he : Real.exp (-x*x/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [mul_self_nonneg x])
  unfold Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic.normal
  exact (mul_le_mul hu he (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
end ModMoment

section ModSignedGap
-- V14NewGramBernsteinSignedGap.lean
open Real Finset MeasureTheory
noncomputable section BodySignedGap
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
open V13.FixedPath Phase.Ellipse.Motion
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option Elab.async false
variable {m n : ℕ} {x y z D B u : ℝ} {g : Family m}
open V13.Flow
variable {i : Fin m} {a b c d w E K : ℝ} {h : ℝ → ℝ}

theorem price_limited (hh : ∀ y, |h y| ≤ 45) (hu : |u| ≤ 45)
    (he : |u-x| ≤ 8.05) (force : Bool) : |row0 force h x u| ≤ 1e4 := by
  have ha : |if force then u-x else (u-x)^2| ≤ (8.05:ℝ)^2 := by
    split
    · exact he.trans (by norm_num)
    · rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) he _
  have hi : |∫ y, rowPart force h u y| ≤ 9250 := by
    rw [←Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (real_base_integral u).1
      (ae_of_all _ fun y => ?_)).trans_eq (real_base_integral u).2
    rw [Real.norm_eq_abs]
    exact real_major force (hh y) hu
  rw [real_row]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.04)]
  linarith only [ha,hi]

theorem ok.row_limited (hg : g.ok n D B) (hh : ∀ y, |h y| ≤ 45)
    (hz : |z| ≤ 1) (i : Fin m) (force : Bool) :
    |givenRow force h g.phase g.shift (g.cuts i.castSucc) (g.cuts i.succ) (g.cells i) z| ≤ 1e4 := by
  let t := blend (cutPos g.phase (g.cuts i.castSucc)) (cutPos g.phase (g.cuts i.succ)) z
  have he : |g.r i z-(t-g.shift)| ≤ 8.05 := by
    rw [r,sub_sub_sub_cancel_right]
    exact ((hg i).facts.effort _ hz).le
  exact price_limited hh ((hg i).facts.signal z hz).le he force

theorem ok.mass_bound (hg : g.ok n D B) (i : Fin m) (j : Fin 48) :
    0 < g.nodeMass i j ∧ g.nodeMass i j ≤ 1 := by
  have h₀ := (nodes j).1
  have h₁ := (hg i).facts.length
  have h₂ := (hg i).length
  have h₃ : ruleCoeff j ≤ 2.001 := (le_abs_self _).trans
    ((single_le_sum (fun k _ => abs_nonneg (ruleCoeff k)) (mem_univ j)).trans
      Phase.Ellipse.Motion.weights)
  have h₄ : 0 < density (cutPos g.phase (g.cuts i.castSucc))
      (cutPos g.phase (g.cuts i.succ)) (ruleNode j) :=
    mul_pos (div_pos (by linarith only [h₁]) (by norm_num)) (Arithmetic.normal_pos _)
  have h₅ := mul_le_mul (div_le_div_of_nonneg_right h₂ (by norm_num : (0:ℝ) ≤ 10))
    (Arithmetic.normal_cap (blend (cutPos g.phase (g.cuts i.castSucc))
      (cutPos g.phase (g.cuts i.succ)) (ruleNode j)/5))
    (Arithmetic.normal_pos _).le (by norm_num)
  exact ⟨mul_pos (by linarith only [h₀]) h₄,(mul_le_mul h₃ h₅ h₄.le (by norm_num)).trans
    (by norm_num)⟩

theorem weighted_square_gap (hw : 0 ≤ w) (ha : |a| ≤ K) (hb : |b| ≤ K)
    (he : w*|a-b| ≤ E) :
    |w*a^2-w*b^2| ≤ (K+K)*E := by
  have h₁ := Round.binary_sum ha hb
  rw [←mul_sub,show a^2-b^2=(a+b)*(a-b) by ring,abs_mul,abs_of_nonneg hw,abs_mul]
  have h₂ := mul_le_mul h₁ he (mul_nonneg hw (abs_nonneg _)) ((abs_nonneg _).trans h₁)
  exact (le_of_eq (by ring : w*(|a+b| * |a-b|) = |a+b| * (w*|a-b|))).trans h₂

theorem weighted_linear_gap (hw : 0 ≤ w) (hc : |c| ≤ K) (he : w*|a-b| ≤ E) :
    |w*(c*a)-w*(c*b)| ≤ K*E := by
  rw [←mul_sub,←mul_sub,abs_mul,abs_of_nonneg hw,abs_mul,mul_left_comm]
  exact mul_le_mul hc he (mul_nonneg hw (abs_nonneg _)) ((abs_nonneg _).trans hc)

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
end BodySignedGap
end ModSignedGap

section ModBoundaryGap
-- V14NewGramBernsteinBoundaryGap.lean
open Real Finset MeasureTheory
noncomputable section BodyBoundaryGap
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
open V13.FixedPath Phase.Ellipse.Motion
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option Elab.async false
variable {m n : ℕ} {x y z D B u : ℝ} {g : Family m}
open V13.Flow
variable {R E : ℝ} {receiver : ℝ → ℝ}


def endpointRatio (g : Family m) (R : ℝ) :=
  ∀ y, |y| ≤ 60 → ∀ i : Fin m, ∀ z : ℝ, z= -1 ∨ z=1 →
    g.edgeDensity i z*gauss (y-g.r i z) ≤ R*g.gridTotal y

def chargeCut (R E : ℝ) := 2e-42*0.08+200*(R*E)*120

theorem edge_limits (g : Family m) (i : Fin m) (z : ℝ) :
    0 < g.edgeDensity i z ∧ g.edgeDensity i z ≤ 0.08 :=
  ⟨div_pos (Arithmetic.normal_pos _) (by norm_num),
    by unfold edgeDensity;linarith only [Arithmetic.normal_cap (g.input i z/5)]⟩

theorem ok.cut_gap [NeZero m] (hg : g.ok n D B)
    (hR : 0 ≤ R) (hφ : g.endpointRatio R)
    (he : ∀ y, g.gridTotal y*|g.grid y-g.fit y| ≤ E)
    (i : Fin m) (hz : z= -1 ∨ z=1) :
    g.edgeDensity i z*|g.cutCost g.fit i z-g.cutCost g.grid i z| ≤ chargeCut R E := by
  have hz' : |z| ≤ 1 := by rcases hz with rfl|rfl <;> norm_num
  obtain ⟨h₀,h₁⟩ := g.edge_limits i z
  have h₂ := hg.full_gap ((hg i).facts.signal z hz').le h₀ hR
    (fun y hy => hφ y hy i z hz) he false (g.input i z-g.shift)
  refine h₂.trans ?_
  norm_num [lip,chargeCut]
  linarith only [h₁]

variable {g₀ : Family (m+1)}




theorem common_weight (g₀ : Family (m+1)) (i : Fin m) :
    g₀.edgeDensity i.castSucc 1 = g₀.cutWeight i ∧ g₀.edgeDensity i.succ (-1) = g₀.cutWeight i := by
  have h₀ (x y : ℝ) : blend x y 1=y := by unfold blend;ring
  have h₁ (x y : ℝ) : blend x y (-1)=x := by unfold blend;ring
  unfold edgeDensity input cutWeight
  rw [h₀,h₁]
  exact ⟨rfl,rfl⟩

theorem ok.jump_limit (hg : g₀.ok n D B) (hr : ∀ y, |receiver y| ≤ 45) (i : Fin m) :
    |g₀.jump receiver i| ≤ 2e4 := by
  have h₀ := hg.row_limited hr (show |(1:ℝ)| ≤ 1 by norm_num) i.castSucc false
  have h₁ := hg.row_limited hr (show |(-1:ℝ)| ≤ 1 by norm_num) i.succ false
  exact (abs_sub _ _).trans ((add_le_add h₀ h₁).trans (by norm_num))

theorem ok.jump_gap (hg : g₀.ok n D B)
    (hR : 0 ≤ R) (hφ : g₀.endpointRatio R)
    (he : ∀ y, g₀.gridTotal y*|g₀.grid y-g₀.fit y| ≤ E) (i : Fin m) :
    g₀.cutWeight i * |g₀.jump g₀.fit i-g₀.jump g₀.grid i| ≤ 2*chargeCut R E := by
  have h₀ := hg.cut_gap hR hφ he i.castSucc (Or.inr (rfl : (1:ℝ)=1))
  have h₁ := hg.cut_gap hR hφ he i.succ (Or.inl (rfl : (-1:ℝ)= -1))
  rw [(g₀.common_weight i).1] at h₀
  rw [(g₀.common_weight i).2] at h₁
  have hw : 0 ≤ g₀.cutWeight i := div_nonneg (Arithmetic.normal_pos _).le (by norm_num)
  rw [jump,jump,sub_sub_sub_comm]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hw).trans ?_
  rw [mul_add,two_mul]
  exact add_le_add h₀ h₁



def bCharge (sq : Bool) (R E : ℝ) := (if sq then 2e4+2e4 else 1.34)*(2*chargeCut R E)

theorem ok.boundary_refit (hg : g₀.ok n D B)
    (hR : 0 ≤ R) (hφ : g₀.endpointRatio R)
    (he : ∀ y, g₀.gridTotal y*|g₀.grid y-g₀.fit y| ≤ E)
    (sq : Bool) (J : Finset (Fin m)) :
    |g₀.boundary sq J g₀.fit-g₀.boundary sq J g₀.grid| ≤ J.card*bCharge sq R E := by
  have h₀ (i : Fin m) : |g₀.edgeTerm sq g₀.fit i-g₀.edgeTerm sq g₀.grid i| ≤ bCharge sq R E := by
    have hw : 0 ≤ g₀.cutWeight i := div_nonneg (Arithmetic.normal_pos _).le (by norm_num)
    have hh := hg.jump_gap hR hφ he i
    cases sq
    · exact weighted_linear_gap hw (hg i.castSucc).facts.v₁ hh
    exact weighted_square_gap hw (hg.jump_limit hg.fit_range i) (hg.jump_limit hg.grid_range i) hh
  rw [boundary,boundary,←sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => h₀ i)).trans_eq (by simp))

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
end BodyBoundaryGap
end ModBoundaryGap

section ModMaterialGap
-- V14NewGramBernsteinMaterialGap.lean
open Real Finset MeasureTheory
noncomputable section BodyMaterialGap
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
open V13.FixedPath Phase.Ellipse.Motion
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option Elab.async false
variable {m n : ℕ} {x y z D B u : ℝ} {g : Family m}


def material (g : Family m) (sq : Bool) (h : ℝ → ℝ) :=
  ∑ i, discreteW (g.trialTest sq h i)


def mCharge (sq : Bool) (E : ℝ) := (if sq then 1e4+1e4 else 2*1.65)*(2e-42+1e4*E*120)

variable [NeZero m] {E : ℝ}

theorem ok.at_point (hg : g.ok n D B)
    (he : ∀ y, g.gridTotal y*|g.grid y-g.fit y| ≤ E)
    (sq : Bool) (i : Fin m) (j : Fin 48) :
    |ruleCoeff j * g.trialTest sq g.fit i (ruleNode j)-
      ruleCoeff j * g.trialTest sq g.grid i (ruleNode j)| ≤ mCharge sq E := by
  let z := ruleNode j
  let X := blend (cutPos g.phase (g.cuts i.castSucc)) (cutPos g.phase (g.cuts i.succ)) z
  let G := fun h => givenRow true h g.phase g.shift (g.cuts i.castSucc)
    (g.cuts i.succ) (g.cells i) z
  let v := physicalEll g.phase g.rate z (g.cuts i.castSucc) (g.cuts i.succ) (g.cells i)
  have hz : |z| ≤ 1 := (nodes j).2.le
  obtain ⟨h₀,h₁⟩ := hg.mass_bound i j
  have hf := hg.full_gap ((hg i).facts.signal z hz).le h₀ (show (0:ℝ) ≤ 1 by norm_num)
    (fun y _ => by rw [one_mul];exact hg.one_node y i j) he true (X-g.shift)
  have hh : g.nodeMass i j*|G g.fit-G g.grid| ≤ 2e-42+1e4*E*120 := by
    refine hf.trans ?_
    rw [lip,if_pos rfl]
    linarith only [h₁]
  have hg₁ : |G g.fit| ≤ 1e4 := hg.row_limited hg.fit_range hz i true
  have hg₂ : |G g.grid| ≤ 1e4 := hg.row_limited hg.grid_range hz i true
  have hv : |v| ≤ 1.65 := ((hg i).facts.ell _ hz).le
  cases sq
  · have ht := weighted_linear_gap h₀.le (Round.mul_bound
      (by norm_num : |(2:ℝ)| ≤ 2) hv) hh
    rw [show 2*v*G g.fit=2*G g.fit*v by ring,
      show 2*v*G g.grid=2*G g.grid*v by ring] at ht
    simp only [trialTest,testReal,Bool.false_eq_true,if_false]
    rw [←mul_assoc (ruleCoeff j),←mul_assoc (ruleCoeff j)]
    exact ht
  · have ht := weighted_square_gap h₀.le hg₁ hg₂ hh
    simp only [trialTest,testReal,if_true]
    rw [←mul_assoc (ruleCoeff j),←mul_assoc (ruleCoeff j)]
    exact ht

theorem ok.material_refit (hg : g.ok n D B)
    (he : ∀ y, g.gridTotal y*|g.grid y-g.fit y| ≤ E) (sq : Bool) :
    |g.material sq g.fit-g.material sq g.grid| ≤ m*(48*mCharge sq E) := by
  rw [material,material,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh (i : Fin m) : |discreteW (g.trialTest sq g.fit i)-
      discreteW (g.trialTest sq g.grid i)| ≤ 48*mCharge sq E := by
    rw [discreteW,discreteW,←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ =>
      hg.at_point he sq i j)).trans_eq ?_)
    simp
  exact (sum_le_sum (fun i _ => hh i)).trans_eq (by simp)

theorem ok.material_total (hg : g.ok n D B)
    (he : ∀ y, g.gridTotal y*|g.grid y-g.fit y| ≤ E) (sq : Bool) :
    |g.exactMaterial sq g.fit-g.material sq g.grid| ≤
      m*(B*(10^5)^2*ruleBudget) + m*(48*mCharge sq E) := by
  have ht := rule_sum (fun i => (hg i).test g.measurable_fit hg.fit_range sq)
  refine (abs_sub_le _ (g.material sq g.fit) _).trans
    (add_le_add ?_ (hg.material_refit he sq))
  rw [abs_sub_comm,material,exactMaterial,←sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ht

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
end BodyMaterialGap
end ModMaterialGap

section ModRefitTotals
-- V14NewGramBernsteinRefitTotals.lean
open Real Finset MeasureTheory
noncomputable section BodyRefitTotals
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
open V13.FixedPath Phase.Ellipse.Motion
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option Elab.async false
variable {m n : ℕ} {x y z D B u : ℝ} {g : Family m}
variable {g₀ : Family (m+1)} {R E L : ℝ}


def gridForce (g₀ : Family (m+1)) :=
  g₀.material false g₀.grid+g₀.boundary false univ g₀.grid

structure Charges (g₀ : Family (m+1)) (L : ℝ) : Prop where
  force : |g₀.continuousForce-g₀.gridForce| < 1e-31
  eta : |g₀.exactMaterial true g₀.fit-g₀.material true g₀.grid| < L
  zeta : ∀ J : Finset (Fin m), |g₀.boundary true J g₀.fit-g₀.boundary true J g₀.grid| < L

def mLimit (m : ℕ) (sq : Bool) (B E : ℝ) :=
  (m:ℝ)*(B*(10^5)^2*ruleBudget)+(m:ℝ)*(48*mCharge sq E)

def allowances (m : ℕ) (B R E L : ℝ) :=
  mLimit (m+1) false B E + (m:ℝ)*bCharge false R E < 1e-31 ∧
    mLimit (m+1) true B E < L ∧ (m:ℝ)*bCharge true R E < L

theorem ok.charges (hg : g₀.ok n D B)
    (hR : 0 ≤ R) (hφ : g₀.endpointRatio R)
    (he : ∀ y, g₀.gridTotal y*|g₀.grid y-g₀.fit y| ≤ E)
    (hE : 0 ≤ E) (hA : allowances m B R E L) :
    g₀.Charges L := by
  obtain ⟨h₁,h₂,h₃⟩ := hA
  refine ⟨?_,(hg.material_total he true).trans_lt h₂,?_⟩
  · have h₄ := hg.boundary_refit hR hφ he false univ
    rw [card_univ,Fintype.card_fin] at h₄
    rw [continuousForce,gridForce,add_sub_add_comm]
    exact (Round.binary_sum (hg.material_total he false) h₄).trans_lt h₁
  intro J
  have h₄ : J.card ≤ m := by simpa using card_le_univ J
  exact (hg.boundary_refit hR hφ he true J).trans_lt
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast h₄)
      (by unfold bCharge chargeCut;rw [if_pos rfl];positivity)).trans_lt h₃)

theorem arc_charges (hx : |x| ≤ 1.05) : (arcFamily x).Charges 1e-26 :=
  (arc hx).charges (show (0:ℝ) ≤ 500 by norm_num)
    (fun _ hy i _ hz => (arc hx).incident_ratio hy i hz)
    (fun y => (arc_refit hx y).le) (by norm_num)
    (by norm_num [allowances,mLimit,bCharge,chargeCut,mCharge,ruleBudget])

theorem wide_charges (hx : |x| ≤ 1.05) : (wideFamily x).Charges 1e-26 :=
  (wide hx).charges (show (0:ℝ) ≤ 500 by norm_num)
    (fun _ hy i _ hz => (wide hx).incident_ratio hy i hz)
    (fun y => (wide_refit hx y).le) (by norm_num)
    (by norm_num [allowances,mLimit,bCharge,chargeCut,mCharge,ruleBudget])

theorem local_charges (hx : |x| ≤ 1.05) : (localFamily x).Charges 1e-33 :=
  (local13 hx).charges (show (0:ℝ) ≤ 200 by norm_num)
    (fun _ hy i _ hz => local_incident_ratio hx hy i hz)
    (fun y => (local_refit hx y).le) (by norm_num)
    (by norm_num [allowances,mLimit,bCharge,chargeCut,mCharge,ruleBudget])

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
end BodyRefitTotals
end ModRefitTotals
