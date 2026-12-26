/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathDetTest_M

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

theorem mon_weighted (h : Data μ U V M) (a y : ℝ) (F : ℝ × ℝ → ℝ) :
    mass μ U V a y*expect μ U V a y F = raw μ U V a y F := by
  rw [expect,mul_div_cancel₀ _ (mass_pos h a y).ne']

theorem noise_eq (h : Data μ U V M) (a y : ℝ) :
    μm μ U V a 1 0 y = y-post μ U V a y := by
  have hv : raw μ U V a y (mon 1 0) = -avg μ U V (factor y y a) := by
    rw [raw,avg,avg,←integral_neg]
    exact integral_congr_ae (.of_forall fun x => by simp only [mon,pow_one,pow_zero,factor];ring)
  rw [μm,mom,expect,hv,shift_first h,post,neg_div,sub_div,
    mul_div_cancel_right₀ _ (mass_pos h a y).ne',neg_sub]

def linearD (m : ℝ) (p : ℝ × ℝ) := p.2*(1+(m-p.1)*p.1)
def squareD (m : ℝ) (p : ℝ × ℝ) :=
  p.2^2*(2+4*(m-p.1)*p.1+(m-p.1)^2*(p.1^2-1))

theorem linearD_moment (h : Law L) (m : ℝ) :
    L (linearD m) = mom L 0 1 + m*mom L 1 1 - mom L 2 1 := by
  refine (evaluate h _ 0 0 0 1 m (-1) 0 0 0 0 0
    (by intro p;simp only [mon,linearD];ring)).trans ?_
  ring

theorem squareD_moment (h : Law L) (m : ℝ) :
    L (squareD m) = (2-m^2)*mom L 0 2+6*m*mom L 1 2+(m^2-5)*mom L 2 2-
      2*m*mom L 3 2+mom L 4 2 := by
  refine (evaluate h _ 0 0 0 0 0 0 (2-m^2) (6*m) (m^2-5) (-2*m) 1
    (by intro p;simp only [mon,squareD];ring)).trans ?_
  ring

def direct (L : (ℝ × ℝ → ℝ) → ℝ) :=
  let m := mom L 1 0
  L (squareD m) - 2*(L (linearD m))^2

theorem direct_formula (h : Data μ U V M) (a y : ℝ) :
    secondVar μ U V a y = mass μ U V a y*direct (expect μ U V a y) := by
  let b := post μ U V a y
  let m := μm μ U V a 1 0 y
  have he (p : ℝ × ℝ) : m-(y-atTime a p) = atTime a p-b := by
    unfold m b
    rw [noise_eq h]
    ring
  have hl : mass μ U V a y*expect μ U V a y (linearD m) =
      avg μ U V (l1 y b a) := by
    rw [mon_weighted h,raw]
    simp only [linearD,he,l1,Flow.D,bell,mul_assoc]
    rfl
  have hs : mass μ U V a y*expect μ U V a y (squareD m) =
      avg μ U V (diag y b a) := by
    rw [mon_weighted h,raw]
    simp only [squareD,he,diag]
    rfl
  change avg μ U V (diag y b a) - 2*(avg μ U V (l1 y b a)/mass μ U V a y)*
    avg μ U V (l1 y b a) = mass μ U V a y *
      (expect μ U V a y (squareD m)-2*(expect μ U V a y (linearD m))^2)
  rw [←hl,←hs,mul_div_cancel_left₀ _ (mass_pos h a y).ne']
  ring

theorem determinant (p q r : ℝ × ℝ) (y : ℝ) :
    detTest p q r = (Matrix.det !![(1:ℝ),y-p.1,p.1*p.2;1,y-q.1,q.1*q.2;1,y-r.1,r.1*r.2])^2 := by
  simp [Matrix.det_fin_three,detTest]
  ring

end Wits.Gaussian.V13.FixedPath
