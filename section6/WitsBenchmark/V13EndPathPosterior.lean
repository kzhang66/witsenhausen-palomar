/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathIdentity

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}
variable {L : (ℝ × ℝ → ℝ) → ℝ}

theorem expect_nonneg (h : Data μ U V M) (a y : ℝ) {F : ℝ × ℝ → ℝ}
    (hf : ∀ p, 0 ≤ F p) : 0 ≤ expect μ U V a y F :=
  div_nonneg (integral_nonneg fun _ => mul_nonneg (hf _) (bell_pos _ _ _).le)
    (mass_pos h _ _).le

theorem det_nonneg (h : Data μ U V M) (a y : ℝ) :
    0 ≤ triple (expect μ U V a y) detTest :=
  expect_nonneg h a y (fun _ => expect_nonneg h a y (fun _ =>
    expect_nonneg h a y (fun _ => sq_nonneg _)))

theorem pair_enough (h : Data μ U V M) (a : ℝ)
    (hp : 0 ≤ ∫ y, mass μ U V a y * triple (expect μ U V a y) pairTest) :
    0 ≤ deriv (deriv (mmse μ U V)) a := by
  have hi := (pair_integrable h a).div_const (4:ℝ)
  have hj := (det_integrable h a).div_const (12:ℝ)
  have hd : 0 ≤ ∫ y, mass μ U V a y * triple (expect μ U V a y) detTest :=
    integral_nonneg fun y => mul_nonneg (mass_pos h a y).le (det_nonneg h a y)
  have he : deriv (deriv (mmse μ U V)) a/2 =
      (∫ y, mass μ U V a y*triple (expect μ U V a y) pairTest)/4 +
      (∫ y, mass μ U V a y*triple (expect μ U V a y) detTest)/12 := by
    rw [pair_identity h,←integral_div,←integral_div,←integral_add hi hj]
    exact integral_congr_ae (.of_forall fun y => by ring)
  linarith

def variance (μ : Measure Ω) (U V : Ω → ℝ) (a y : ℝ) :=
  μm μ U V a 2 0 y - μm μ U V a 1 0 y^2

theorem var_eq (h : Data μ U V M) (a y : ℝ) :
    variance μ U V a y = expect μ U V a y (fun p => (y-p.1-post μ U V a y)^2) := by
  have hi := law h a y
  let b := post μ U V a y
  refine Eq.symm ((evaluate hi _ ((y-b)^2) (-2*(y-b)) 1 0 0 0 0 0 0 0 0
    (by intro p;unfold mon b;ring)).trans ?_)
  rw [variance,noise_eq h]
  change _ = mom _ 2 0 - (y-b)^2
  rw [show mom (expect μ U V a y) 1 0 = y-b from noise_eq h a y]
  ring

theorem observation_derivative (h : Data μ U V M) (a y : ℝ) :
    HasDerivAt (post μ U V a) (variance μ U V a y) y := by
  have hd := (hasDerivAt_id' y).fun_sub (normalized_diff h a 1 0 y)
  have he : (fun z => z-μm μ U V a 1 0 z) = post μ U V a := by
    funext z
    rw [noise_eq h,sub_sub_cancel]
  simp only [he] at hd
  convert hd using 1
  simp only [variance,μm,Nat.reduceSub,Nat.reduceAdd,Nat.cast_one,mom_one (law h a y)]
  ring

theorem post_monotone (h : Data μ U V M) (a : ℝ) : Monotone (post μ U V a) := by
  intro x y hxy
  have he := slope_gives_increment hxy
    (fun z _ => observation_derivative h a z) (m:=0)
    (fun z _ => by rw [var_eq h];exact expect_nonneg h _ _ (fun p => sq_nonneg _))
  simpa using he

end Wits.Gaussian.V13.FixedPath
