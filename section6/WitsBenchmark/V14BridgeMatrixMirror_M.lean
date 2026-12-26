/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14BridgeMatrixBins

@[expose] public section

/-! ### V14BridgeMatrixMirror -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open MatrixProof Packet
variable {j : Bin} {w z : Window} {b : ℝ} {f : ℝ → ℝ}
def reflected (w : Window) : Window where
  zone := (fun y : ℝ => -y) ⁻¹' w.zone
  density := fun y => w.density (-y)
  upper := fun y => w.upper (-y)

theorem ceiling_neg (b : ℝ) : ceilingMass false b = ceilingMass true b := by
  have hm := neg_source.measure_preimage (measurableSet_Ici (a:=b)).nullMeasurableSet
  exact congrArg ENNReal.toReal hm

theorem reflect_test (hw : MeasurableSet w.zone) (u x v : ℝ) :
    testPrice false (reflected w) u x v = testPrice true w u (-x) (-v) := by
  have he : (reflected w).zone.indicator (proxy false (reflected w).density (reflected w).upper u v)
      = fun y => w.zone.indicator (proxy true w.density w.upper u (-v)) (-y) := by
    funext y
    have h : φ v y = φ (-v) (-y) := by
      simp only [φ,gaussianPDFReal_def,neg_sub_neg,sub_sq_comm v y]
    by_cases hy : -y ∈ w.zone
    · rw [indicator_of_mem (show y ∈ (reflected w).zone from hy),indicator_of_mem hy]
      simp only [proxy,reflected,signed,h,if_true,Bool.false_eq_true,if_false]
    rw [indicator_of_notMem (show y ∉ (reflected w).zone from hy),indicator_of_notMem hy]
  have hm : MeasurableSet (reflected w).zone := hw.preimage measurable_neg
  rw [testPrice,testPrice,neg_sub_neg,sub_sq_comm x v,
    ←integral_indicator hm,←integral_indicator hw,he,integral_neg_eq_self _ volume]

theorem states_neg (x : ℝ) : x ∈ states false ↔ -x ∈ states true := by
  change x ∈ Ico (-55.4:ℝ) (-49.4) ↔ -x ∈ Ioc (49.4:ℝ) 55.4
  constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]

theorem reflect_source (hi : IntegrableOn f (states true) classical.source) :
    IntegrableOn (fun x => f (-x)) (states false) classical.source ∧
    (∫ x in states false, f (-x) ∂classical.source) =
      ∫ x in states true, f x ∂classical.source := by
  let m : MeasurableEquiv ℝ ℝ := ⟨⟨Neg.neg,Neg.neg,neg_neg,neg_neg⟩,measurable_neg,measurable_neg⟩
  have he : (states false).indicator (fun x => f (-x)) =
      ((states true).indicator f) ∘ (fun x => -x) := by
    funext x
    by_cases hx : x ∈ states false
    · rw [indicator_of_mem hx,Function.comp_apply,indicator_of_mem ((states_neg x).mp hx)]
    rw [indicator_of_notMem hx,Function.comp_apply,indicator_of_notMem (mt (states_neg x).mpr hx)]
  have h₁ := (integrable_indicator_iff (states_meas true)).mpr hi
  rw [←integrable_indicator_iff (states_meas false),←integral_indicator (states_meas false),
    ←integral_indicator (states_meas true),he]
  exact ⟨(neg_source.integrable_comp h₁.aestronglyMeasurable).mpr h₁,
    neg_source.integral_comp m.measurableEmbedding _⟩

theorem mirror_minorant (hw : MeasurableSet w.zone) (hz : MeasurableSet z.zone)
    (hf : Minorant true j w z b f) :
    Minorant false j (reflected w) (reflected z) b (fun x => f (-x)) := by
  obtain ⟨hin,he⟩ := reflect_source hf.integrable
  refine ⟨hin,hf.sum.trans_eq he.symm,?_,?_⟩
  · intro x hx hx' v hv
    rw [ceiling_neg,reflect_test hw]
    exact hf.lo (-x) ((states_neg _).mp hx) hx' (-v) hv
  · intro x hx hx' v hv
    rw [ceiling_neg,reflect_test hz]
    exact hf.hi (-x) ((states_neg _).mp hx) hx' (-v) hv
end Wits.Gaussian.V14.RayProof
end
end

/-! ### V14BridgeMatrixWindows -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Packet

/-- Constants in the first two calls to ray.inputs in the v14 calculation.
    A includes the variance correction. The other mass is multiplied by
    the corresponding upper Taylor factor B. Units here are unscaled. -/
structure Params where
  A : ℝ
  M : ℝ
  B : ℝ
  l : ℝ
  u : ℝ
  H : ℝ
  G : ℝ

def rates (i : Bool) : Params :=
  if i then ⟨3.3909249125e-16,3.3932394370e-16,1.0147340706,44.6083,44.6090,44.6097,44.6120⟩
  else ⟨3.3803154331e-16,3.4037294473e-16,1.0193684806,44.6058,44.6115,44.6124,44.6431⟩

def nearDensity (y : ℝ) : ℝ :=
  if y ≤ 47 then 0.9997 * 8.04e-11 * φ 35.898 y else 0

def farUpper (a : Params) (y : ℝ) : ℝ := a.B * a.M * φ a.l y

def lowerDensity (a : Params) (y : ℝ) : ℝ :=
  a.A * min (φ a.l y) (φ a.u y) + nearDensity y

def upperMean (a : Params) (y : ℝ) :=
  if y < 44.59 then a.H - (a.H-35.96)*nearDensity y / (nearDensity y + farUpper a y)
  else if y ≤ 47 then a.H else a.G

def lowWindow (i : Bool) : Window := ⟨Icc 38 53,lowerDensity (rates i),upperMean (rates i)⟩
def highWindow (i : Bool) : Window :=
  ⟨Icc 47 53,fun y => (rates i).A * φ (rates i).l y,fun _ => (rates i).G⟩

theorem rates_ok (i : Bool) :
    0 < (rates i).A ∧ 0 < (rates i).M ∧ 0 < (rates i).B ∧ (rates i).l ≤ (rates i).u ∧
    (rates i).u ≤ 47 ∧ 35.96 ≤ (rates i).H ∧ (rates i).H ≤ (rates i).G := by
  cases i <;> norm_num [rates]

theorem low_pos (i : Bool) (y : ℝ) : 0 ≤ lowerDensity (rates i) y := by
  apply add_nonneg (mul_nonneg (rates_ok i).1.le
    (le_min (phi_pos _ _).le (phi_pos _ _).le))
  unfold nearDensity
  split
  · exact mul_nonneg (by norm_num) (phi_pos _ _).le
  exact le_rfl

theorem gaussian_order {l u y : ℝ} (h₀ : l ≤ u) (h₁ : u ≤ y) : φ l y ≤ φ u y := by
  unfold φ gaussianPDFReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (neg_le_neg
    (pow_le_pow_left₀ (sub_nonneg.mpr h₁) (sub_le_sub_left h₀ y) _)) (by positivity)

theorem high_le (i : Bool) (y : ℝ) (hy : 47 ≤ y) :
    (highWindow i).density y ≤ (lowWindow i).density y ∧
    (lowWindow i).upper y ≤ (highWindow i).upper y := by
  obtain ⟨_,_,_,ha,hb,_,hd⟩ := rates_ok i
  change _ ≤ lowerDensity (rates i) y ∧ upperMean (rates i) y ≤ (rates i).G
  rw [lowerDensity,min_eq_left (gaussian_order ha (hb.trans hy)),upperMean,
    if_neg (show ¬ y < 44.59 by linarith only [hy])]
  constructor
  · apply le_add_of_nonneg_right
    unfold nearDensity
    split
    · exact mul_nonneg (by norm_num) (phi_pos _ _).le
    exact le_rfl
  split
  · exact hd
  exact le_rfl
end Wits.Gaussian.V14.RayProof
end
end
