/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleConvert

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Raw

def rawGap (U : ℤ) : ℤ := 1040*U-lowerSite U*den
def initialR (v : ℤ) (a : ℝ) := (startI v a,ratioI a)
def launchR (p : Atom) : Launch :=
  let U := p.2.1
  let v := p.2.2
  (lowerSite U,startI v (lowerGap U),ratioI (lowerGap U),startI v (upperGap U),ratioI (upperGap U))

theorem left_offset (U : ℤ) : lowerGap U = (rawGap U:ℝ)/(1040*den) := by
  have hs := positive
  simp only [lowerGap,cents,rawGap,scale_code]
  push_cast
  field_simp

theorem right_offset (U : ℤ) : upperGap U = ((den-rawGap U:ℤ):ℝ)/(1040*den) := by
  have hs := positive
  simp only [upperGap,cents,rawGap,scale_code]
  push_cast
  field_simp
  ring

theorem initial_exact (m a : ℤ) :
    initial m a = initialR m ((a:ℝ)/(1040*den)) := by
  have hp := den_pos
  have h1 : exponential (-a^2) (2*(1040*den)^2) =
      expLo (-((a:ℝ)/(1040*den))^2/2) := by
    rw [exponential_code _ (by positivity)]
    push_cast
    apply congrArg expLo
    ring
  have h2 : exponential (-(2*a+den)) (2*1040^2*den) =
      expLo (-((a:ℝ)/(1040*den))*dx-dx^2/2) := by
    rw [exponential_code _ (by positivity)]
    push_cast
    apply congrArg expLo
    have hh : (0:ℝ)<den := Int.cast_pos.mpr hp
    unfold dx
    field_simp
    ring
  rw [initial,initialR,startI,ratioI,h1,h2,scale_code,normal_code]

theorem launch_exact (p : Atom) : launch p = launchR p := by
  let a := p.2.1
  let m := p.2.2
  have he : 1040*a/den = lowerSite a := by rw [scale_code];rfl
  unfold launch
  dsimp only
  rw [show 1040*p.2.1/den = lowerSite p.2.1 from he]
  change (lowerSite a,(initial m (rawGap a)).1,(initial m (rawGap a)).2,
    (initial m (den-rawGap a)).1,(initial m (den-rawGap a)).2) = _
  rw [initial_exact,initial_exact,← left_offset,← right_offset]
  rfl

theorem drift_exact : dropI = driftI := by
  rw [dropI,exponential_code _ (by norm_num),driftI,dx]
  push_cast
  congr 1
  ring

end Wits.Gaussian.Reference.Rule
