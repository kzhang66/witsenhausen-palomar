/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathPoly

@[expose] public section

/-! ### V13EndPathDetTest -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {L : (ℝ × ℝ → ℝ) → ℝ}

def detTest (p q r : ℝ × ℝ) :=
  ((q.1-r.1)*p.1*p.2+(r.1-p.1)*q.1*q.2+(p.1-q.1)*r.1*r.2)^2

theorem detTest_r (h : Law L) (p q : ℝ × ℝ) :
    L (fun r : ℝ × ℝ => p.2^2*p.1^2*q.1^2 - 2*p.2^2*p.1^2*q.1*r.1 + p.2^2*p.1^2*r.1^2 - 2*p.2*q.2*p.1^2*q.1^2 + 2*p.2*q.2*p.1^2*q.1*r.1 + 2*p.2*q.2*p.1*q.1^2*r.1 - 2*p.2*q.2*p.1*q.1*r.1^2 + 2*p.2*r.2*p.1^2*q.1*r.1 - 2*p.2*r.2*p.1^2*r.1^2 - 2*p.2*r.2*p.1*q.1^2*r.1 + 2*p.2*r.2*p.1*q.1*r.1^2 + q.2^2*p.1^2*q.1^2 - 2*q.2^2*p.1*q.1^2*r.1 + q.2^2*q.1^2*r.1^2 - 2*q.2*r.2*p.1^2*q.1*r.1 + 2*q.2*r.2*p.1*q.1^2*r.1 + 2*q.2*r.2*p.1*q.1*r.1^2 - 2*q.2*r.2*q.1^2*r.1^2 + r.2^2*p.1^2*r.1^2 - 2*r.2^2*p.1*q.1*r.1^2 + r.2^2*q.1^2*r.1^2) =
    -2*(mom L 1 0)*p.2^2*p.1^2*q.1 + 2*(mom L 1 0)*p.2*q.2*p.1^2*q.1 + 2*(mom L 1 0)*p.2*q.2*p.1*q.1^2 - 2*(mom L 1 0)*q.2^2*p.1*q.1^2 + 2*(mom L 1 1)*p.2*p.1^2*q.1 - 2*(mom L 1 1)*p.2*p.1*q.1^2 - 2*(mom L 1 1)*q.2*p.1^2*q.1 + 2*(mom L 1 1)*q.2*p.1*q.1^2 + (mom L 2 0)*p.2^2*p.1^2 - 2*(mom L 2 0)*p.2*q.2*p.1*q.1 + (mom L 2 0)*q.2^2*q.1^2 - 2*(mom L 2 1)*p.2*p.1^2 + 2*(mom L 2 1)*p.2*p.1*q.1 + 2*(mom L 2 1)*q.2*p.1*q.1 - 2*(mom L 2 1)*q.2*q.1^2 + (mom L 2 2)*p.1^2 - 2*(mom L 2 2)*p.1*q.1 + (mom L 2 2)*q.1^2 + p.2^2*p.1^2*q.1^2 - 2*p.2*q.2*p.1^2*q.1^2 + q.2^2*p.1^2*q.1^2 := by
  refine (evaluate h _
      (p.2^2*p.1^2*q.1^2 - 2*p.2*q.2*p.1^2*q.1^2 + q.2^2*p.1^2*q.1^2) (-2*p.2^2*p.1^2*q.1 + 2*p.2*q.2*p.1^2*q.1 + 2*p.2*q.2*p.1*q.1^2 - 2*q.2^2*p.1*q.1^2) (p.2^2*p.1^2 - 2*p.2*q.2*p.1*q.1 + q.2^2*q.1^2)
      0 (2*p.2*p.1^2*q.1 - 2*p.2*p.1*q.1^2 - 2*q.2*p.1^2*q.1 + 2*q.2*p.1*q.1^2) (-2*p.2*p.1^2 + 2*p.2*p.1*q.1 + 2*q.2*p.1*q.1 - 2*q.2*q.1^2)
      0 0 (p.1^2 - 2*p.1*q.1 + q.1^2)
      0 0
      (by intro r;simp only [mon];ring)).trans ?_
  ring

theorem detTest_q (h : Law L) (p : ℝ × ℝ) :
    L (fun q : ℝ × ℝ => -2*(mom L 1 0)*p.2^2*p.1^2*q.1 + 2*(mom L 1 0)*p.2*q.2*p.1^2*q.1 + 2*(mom L 1 0)*p.2*q.2*p.1*q.1^2 - 2*(mom L 1 0)*q.2^2*p.1*q.1^2 + 2*(mom L 1 1)*p.2*p.1^2*q.1 - 2*(mom L 1 1)*p.2*p.1*q.1^2 - 2*(mom L 1 1)*q.2*p.1^2*q.1 + 2*(mom L 1 1)*q.2*p.1*q.1^2 + (mom L 2 0)*p.2^2*p.1^2 - 2*(mom L 2 0)*p.2*q.2*p.1*q.1 + (mom L 2 0)*q.2^2*q.1^2 - 2*(mom L 2 1)*p.2*p.1^2 + 2*(mom L 2 1)*p.2*p.1*q.1 + 2*(mom L 2 1)*q.2*p.1*q.1 - 2*(mom L 2 1)*q.2*q.1^2 + (mom L 2 2)*p.1^2 - 2*(mom L 2 2)*p.1*q.1 + (mom L 2 2)*q.1^2 + p.2^2*p.1^2*q.1^2 - 2*p.2*q.2*p.1^2*q.1^2 + q.2^2*p.1^2*q.1^2) =
    -2*(mom L 1 0)^2*p.2^2*p.1^2 + 4*(mom L 1 0)*(mom L 1 1)*p.2*p.1^2 + 4*(mom L 1 0)*(mom L 2 1)*p.2*p.1 - 4*(mom L 1 0)*(mom L 2 2)*p.1 - 2*(mom L 1 1)^2*p.1^2 - 4*(mom L 1 1)*(mom L 2 0)*p.2*p.1 + 4*(mom L 1 1)*(mom L 2 1)*p.1 + 2*(mom L 2 0)*(mom L 2 2) + 2*(mom L 2 0)*p.2^2*p.1^2 - 2*(mom L 2 1)^2 - 4*(mom L 2 1)*p.2*p.1^2 + 2*(mom L 2 2)*p.1^2 := by
  refine (evaluate h _
      ((mom L 2 0)*p.2^2*p.1^2 - 2*(mom L 2 1)*p.2*p.1^2 + (mom L 2 2)*p.1^2) (-2*(mom L 1 0)*p.2^2*p.1^2 + 2*(mom L 1 1)*p.2*p.1^2 + 2*(mom L 2 1)*p.2*p.1 - 2*(mom L 2 2)*p.1) (-2*(mom L 1 1)*p.2*p.1 + (mom L 2 2) + p.2^2*p.1^2)
      0 (2*(mom L 1 0)*p.2*p.1^2 - 2*(mom L 1 1)*p.1^2 - 2*(mom L 2 0)*p.2*p.1 + 2*(mom L 2 1)*p.1) (2*(mom L 1 0)*p.2*p.1 + 2*(mom L 1 1)*p.1 - 2*(mom L 2 1) - 2*p.2*p.1^2)
      0 0 (-2*(mom L 1 0)*p.1 + (mom L 2 0) + p.1^2)
      0 0
      (by intro q;simp only [mon];ring)).trans ?_
  ring

theorem detTest_p (h : Law L) :
    L (fun p : ℝ × ℝ => -2*(mom L 1 0)^2*p.2^2*p.1^2 + 4*(mom L 1 0)*(mom L 1 1)*p.2*p.1^2 + 4*(mom L 1 0)*(mom L 2 1)*p.2*p.1 - 4*(mom L 1 0)*(mom L 2 2)*p.1 - 2*(mom L 1 1)^2*p.1^2 - 4*(mom L 1 1)*(mom L 2 0)*p.2*p.1 + 4*(mom L 1 1)*(mom L 2 1)*p.1 + 2*(mom L 2 0)*(mom L 2 2) + 2*(mom L 2 0)*p.2^2*p.1^2 - 2*(mom L 2 1)^2 - 4*(mom L 2 1)*p.2*p.1^2 + 2*(mom L 2 2)*p.1^2) =
    -6*(mom L 1 0)^2*(mom L 2 2) + 12*(mom L 1 0)*(mom L 1 1)*(mom L 2 1) - 6*(mom L 1 1)^2*(mom L 2 0) + 6*(mom L 2 0)*(mom L 2 2) - 6*(mom L 2 1)^2 := by
  refine (evaluate h _
      (2*(mom L 2 0)*(mom L 2 2) - 2*(mom L 2 1)^2) (-4*(mom L 1 0)*(mom L 2 2) + 4*(mom L 1 1)*(mom L 2 1)) (-2*(mom L 1 1)^2 + 2*(mom L 2 2))
      0 (4*(mom L 1 0)*(mom L 2 1) - 4*(mom L 1 1)*(mom L 2 0)) (4*(mom L 1 0)*(mom L 1 1) - 4*(mom L 2 1))
      0 0 (-2*(mom L 1 0)^2 + 2*(mom L 2 0))
      0 0
      (by intro p;simp only [mon];ring)).trans ?_
  ring

theorem detTest_moment (h : Law L) :
    triple L detTest = 6*((mom L 2 0-mom L 1 0^2)*(mom L 2 2-mom L 1 1^2) -
        (mom L 2 1-mom L 1 0*mom L 1 1)^2) := by
  unfold triple detTest
  have h₁ (p q : ℝ × ℝ) : L (fun r : ℝ × ℝ => ((q.1-r.1)*p.1*p.2+(r.1-p.1)*q.1*q.2+(p.1-q.1)*r.1*r.2)^2) =
      -2*(mom L 1 0)*p.2^2*p.1^2*q.1 + 2*(mom L 1 0)*p.2*q.2*p.1^2*q.1 + 2*(mom L 1 0)*p.2*q.2*p.1*q.1^2 - 2*(mom L 1 0)*q.2^2*p.1*q.1^2 + 2*(mom L 1 1)*p.2*p.1^2*q.1 - 2*(mom L 1 1)*p.2*p.1*q.1^2 - 2*(mom L 1 1)*q.2*p.1^2*q.1 + 2*(mom L 1 1)*q.2*p.1*q.1^2 + (mom L 2 0)*p.2^2*p.1^2 - 2*(mom L 2 0)*p.2*q.2*p.1*q.1 + (mom L 2 0)*q.2^2*q.1^2 - 2*(mom L 2 1)*p.2*p.1^2 + 2*(mom L 2 1)*p.2*p.1*q.1 + 2*(mom L 2 1)*q.2*p.1*q.1 - 2*(mom L 2 1)*q.2*q.1^2 + (mom L 2 2)*p.1^2 - 2*(mom L 2 2)*p.1*q.1 + (mom L 2 2)*q.1^2 + p.2^2*p.1^2*q.1^2 - 2*p.2*q.2*p.1^2*q.1^2 + q.2^2*p.1^2*q.1^2 := by
    convert detTest_r h p q using 2
    funext r
    ring
  simp_rw [h₁,detTest_q h,detTest_p h]
  ring

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathNoise -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}
variable {L : (ℝ × ℝ → ℝ) → ℝ}

def μm (μ : Measure Ω) (U V : Ω → ℝ) (a : ℝ) (i j : ℕ) (y : ℝ) :=
  mom (expect μ U V a y) i j
def column (a : ℝ) (i j : ℕ) (y : ℝ) (p : ℝ × ℝ) :=
  mon i j (y-atTime a p,p.2)*bell y a p

theorem mass_diff (h : Data μ U V M) (a y : ℝ) :
    HasDerivAt (mass μ U V a) (-mass μ U V a y*μm μ U V a 1 0 y) y := by
  have hn := mass_pos h a y
  have he : HasDerivAt (mass μ U V a) (avg μ U V (fun p => -column a 1 0 y p)) y := by
    refine average_diff h (F:=fun x => bell x a) (G:=fun x p => -column a 1 0 x p) ?_ ?_ ?_ y
    · unfold Function.uncurry bell gauss atTime;fun_prop
    · unfold Function.uncurry column mon bell gauss atTime;fun_prop
    · intro x p
      refine HasDerivAt.congr_deriv ((gauss_deriv (x-atTime a p)).comp x ((hasDerivAt_id' x).sub_const (atTime a p))) ?_
      simp only [column,mon,bell,pow_one,pow_zero,mul_one,neg_mul]
  rw [show -mass μ U V a y*μm μ U V a 1 0 y = avg μ U V (fun p => -column a 1 0 y p) by
    rw [μm,mom,expect,neg_mul,mul_div_cancel₀ _ hn.ne',avg,integral_neg];rfl]
  exact he

theorem column_diff (a : ℝ) (i j : ℕ) (p : ℝ × ℝ) (y : ℝ) :
    HasDerivAt (fun x => column a i j x p)
      ((i:ℝ)*column a (i-1) j y p-column a (i+1) j y p) y := by
  have hx := (hasDerivAt_id' y).sub_const (atTime a p)
  have hg := (gauss_deriv (y-atTime a p)).comp y hx
  refine HasDerivAt.congr_deriv ((((hx.fun_pow i).mul_const (p.2^j)).fun_mul hg)) ?_
  unfold column mon bell
  simp only [pow_succ,Function.comp_apply]
  ring

theorem raw_diff (h : Data μ U V M) (a : ℝ) (i j : ℕ) (y : ℝ) :
    HasDerivAt (fun x => raw μ U V a x (mon i j))
      ((i:ℝ)*raw μ U V a y (mon (i-1) j) - raw μ U V a y (mon (i+1) j)) y := by
  have hi (k) := average_integrable h (F:=column a k j y)
    (by unfold column mon bell gauss atTime;fun_prop)
  have hd := average_diff h (F:=column a i j)
    (G:=fun x p => (i:ℝ)*column a (i-1) j x p-column a (i+1) j x p)
    (by unfold Function.uncurry column mon bell gauss atTime;fun_prop)
    (by unfold Function.uncurry column mon bell gauss atTime;fun_prop)
    (fun x p => column_diff a i j p x) y
  rw [integral_sub ((hi (i-1)).const_mul _) (hi (i+1)),integral_const_mul] at hd
  exact hd

theorem normalized_diff (h : Data μ U V M) (a : ℝ) (i j : ℕ) (y : ℝ) :
    HasDerivAt (μm μ U V a i j)
      ((i:ℝ)*μm μ U V a (i-1) j y-μm μ U V a (i+1) j y+
        μm μ U V a 1 0 y*μm μ U V a i j y) y := by
  have hn := mass_pos h a y
  refine HasDerivAt.congr_deriv ((raw_diff h a i j y).div (mass_diff h a y) hn.ne') ?_
  unfold μm mom expect
  field_simp
  ring

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathPairTest -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {L : (ℝ × ℝ → ℝ) → ℝ}

def pairTest (p q _ : ℝ × ℝ) :=
  (p.1^2*q.1^2+p.1*q.1-p.1^2-q.1^2)*(p.2-q.2)^2

theorem pairTest_r (h : Law L) (p q : ℝ × ℝ) :
    L (fun _ : ℝ × ℝ => p.2^2*p.1^2*q.1^2 - p.2^2*p.1^2 + p.2^2*p.1*q.1 - p.2^2*q.1^2 - 2*p.2*q.2*p.1^2*q.1^2 + 2*p.2*q.2*p.1^2 - 2*p.2*q.2*p.1*q.1 + 2*p.2*q.2*q.1^2 + q.2^2*p.1^2*q.1^2 - q.2^2*p.1^2 + q.2^2*p.1*q.1 - q.2^2*q.1^2) =
    p.2^2*p.1^2*q.1^2 - p.2^2*p.1^2 + p.2^2*p.1*q.1 - p.2^2*q.1^2 - 2*p.2*q.2*p.1^2*q.1^2 + 2*p.2*q.2*p.1^2 - 2*p.2*q.2*p.1*q.1 + 2*p.2*q.2*q.1^2 + q.2^2*p.1^2*q.1^2 - q.2^2*p.1^2 + q.2^2*p.1*q.1 - q.2^2*q.1^2 := by
  refine (evaluate h _
      (p.2^2*p.1^2*q.1^2 - p.2^2*p.1^2 + p.2^2*p.1*q.1 - p.2^2*q.1^2 - 2*p.2*q.2*p.1^2*q.1^2 + 2*p.2*q.2*p.1^2 - 2*p.2*q.2*p.1*q.1 + 2*p.2*q.2*q.1^2 + q.2^2*p.1^2*q.1^2 - q.2^2*p.1^2 + q.2^2*p.1*q.1 - q.2^2*q.1^2) 0 0
      0 0 0
      0 0 0
      0 0
      (by intro r;simp only [mon];ring)).trans ?_
  ring

theorem pairTest_q (h : Law L) (p : ℝ × ℝ) :
    L (fun q : ℝ × ℝ => p.2^2*p.1^2*q.1^2 - p.2^2*p.1^2 + p.2^2*p.1*q.1 - p.2^2*q.1^2 - 2*p.2*q.2*p.1^2*q.1^2 + 2*p.2*q.2*p.1^2 - 2*p.2*q.2*p.1*q.1 + 2*p.2*q.2*q.1^2 + q.2^2*p.1^2*q.1^2 - q.2^2*p.1^2 + q.2^2*p.1*q.1 - q.2^2*q.1^2) =
    2*(mom L 0 1)*p.2*p.1^2 - (mom L 0 2)*p.1^2 + (mom L 1 0)*p.2^2*p.1 - 2*(mom L 1 1)*p.2*p.1 + (mom L 1 2)*p.1 + (mom L 2 0)*p.2^2*p.1^2 - (mom L 2 0)*p.2^2 - 2*(mom L 2 1)*p.2*p.1^2 + 2*(mom L 2 1)*p.2 + (mom L 2 2)*p.1^2 - (mom L 2 2) - p.2^2*p.1^2 := by
  refine (evaluate h _
      (-p.2^2*p.1^2) (p.2^2*p.1) (p.2^2*p.1^2 - p.2^2)
      (2*p.2*p.1^2) (-2*p.2*p.1) (-2*p.2*p.1^2 + 2*p.2)
      (-p.1^2) (p.1) (p.1^2 - 1)
      0 0
      (by intro q;simp only [mon];ring)).trans ?_
  ring

theorem pairTest_p (h : Law L) :
    L (fun p : ℝ × ℝ => 2*(mom L 0 1)*p.2*p.1^2 - (mom L 0 2)*p.1^2 + (mom L 1 0)*p.2^2*p.1 - 2*(mom L 1 1)*p.2*p.1 + (mom L 1 2)*p.1 + (mom L 2 0)*p.2^2*p.1^2 - (mom L 2 0)*p.2^2 - 2*(mom L 2 1)*p.2*p.1^2 + 2*(mom L 2 1)*p.2 + (mom L 2 2)*p.1^2 - (mom L 2 2) - p.2^2*p.1^2) =
    4*(mom L 0 1)*(mom L 2 1) - 2*(mom L 0 2)*(mom L 2 0) + 2*(mom L 1 0)*(mom L 1 2) - 2*(mom L 1 1)^2 + 2*(mom L 2 0)*(mom L 2 2) - 2*(mom L 2 1)^2 - 2*(mom L 2 2) := by
  refine (evaluate h _
      (-(mom L 2 2)) ((mom L 1 2)) (-(mom L 0 2) + (mom L 2 2))
      (2*(mom L 2 1)) (-2*(mom L 1 1)) (2*(mom L 0 1) - 2*(mom L 2 1))
      (-(mom L 2 0)) ((mom L 1 0)) ((mom L 2 0) - 1)
      0 0
      (by intro p;simp only [mon];ring)).trans ?_
  ring

theorem pairTest_moment (h : Law L) :
    triple L pairTest = 2*(mom L 2 2*mom L 2 0+mom L 1 2*mom L 1 0-mom L 2 2-mom L 0 2*mom L 2 0-
      (mom L 2 1^2+mom L 1 1^2-2*mom L 2 1*mom L 0 1)) := by
  unfold triple pairTest
  have h₁ (p q : ℝ × ℝ) : L (fun _ : ℝ × ℝ => (p.1^2*q.1^2+p.1*q.1-p.1^2-q.1^2)*(p.2-q.2)^2) =
      p.2^2*p.1^2*q.1^2 - p.2^2*p.1^2 + p.2^2*p.1*q.1 - p.2^2*q.1^2 - 2*p.2*q.2*p.1^2*q.1^2 + 2*p.2*q.2*p.1^2 - 2*p.2*q.2*p.1*q.1 + 2*p.2*q.2*q.1^2 + q.2^2*p.1^2*q.1^2 - q.2^2*p.1^2 + q.2^2*p.1*q.1 - q.2^2*q.1^2 := by
    convert pairTest_r h p q using 2
    funext r
    ring
  simp_rw [h₁,pairTest_q h,pairTest_p h]
  ring

end Wits.Gaussian.V13.FixedPath
end
end
