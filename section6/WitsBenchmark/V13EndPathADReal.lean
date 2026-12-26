/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADJets

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem Ddisk_real (n : ℕ) (x : ℝ) : (Ddisk n x).im = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Ddisk]
  | one => simp [Ddisk]
  | more n h₁ h₂ =>
    rw [Ddisk,Treal]
    simp only [Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.im_ofNat,Complex.ofReal_im,
      h₁,h₂,zero_mul,mul_zero,add_zero,sub_zero]

theorem slopeDisk_real (θ : ℝ) (i : Fin 13) (x : ℝ) : (slopeDisk i θ x).im = 0 := by
  simp only [slopeDisk,doubleOp,indexU,rowD,original_extension,Complex.im_sum,
    Complex.mul_im,Complex.ofReal_im,Ddisk_real,mul_zero,zero_mul,add_zero,Finset.sum_const_zero]

theorem ell_formula (θ : ℝ) (i : Fin 13) (x : ℝ) :
    argE θ i x = argD θ i x - argV θ i x*argZ θ i x*2/phaseLength θ i := by
  rw [argE,ell,Complex.sub_re,diskLength,length_extension,Complex.div_ofReal_re,
    Complex.mul_re,Complex.im_ofNat,Complex.re_ofNat,Complex.mul_re,slopeDisk_real]
  simp only [argD,argV,argZ,mul_zero,sub_zero]

theorem argX_space (θ : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (argX θ i) (phaseLength θ i/2) x := by
  simpa only [mul_one,argX,pointW,phaseLength,spanW] using!
    (((hasDerivAt_id' x).const_mul (phaseLength θ i/2)).add_const
      ((phaseCut θ i.succ+phaseCut θ i.castSucc)/2))

theorem argV_affine (θ : ℝ) (i : Fin 13) (x : ℝ) :
    argV θ i x = argL θ i/2*x+(argB θ i.succ+argB θ i.castSucc)/2 :=
  (argX_diff θ i x).unique ((((argL_diff θ i).div_const 2).mul_const x).add
    (((argB_diff θ i.succ).add (argB_diff θ i.castSucc)).div_const 2))

theorem argV_space (θ : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (argV θ i) (argL θ i/2) x := by
  rw [funext (argV_affine θ i)]
  simpa only [mul_one] using (((hasDerivAt_id' x).const_mul (argL θ i/2)).add_const
    ((argB θ i.succ+argB θ i.castSucc)/2))

end Wits.Gaussian.V13.FixedPath
